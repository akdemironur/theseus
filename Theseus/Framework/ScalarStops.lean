import Theseus.Framework.ScalarSearch
import Theseus.Framework.ScalarCall

/-! Early returns in read-only scans. An in-loop return evaluates the
    expression in the current scope, then skips pending instructions
    while retiring all private bindings up to the call boundary. -/
namespace Theseus.Framework.Buffer.Scalar
open Logic Logic.Indexed

variable {p : Program} {c : View} {ρ : Env} {n cost : Nat} {code : Code}
    {x answer : Int} {e : Expr} {ds : List Binding} {ss : List Stmt}

/-- The continuation reached by a return, after the first jump. -/
def Cleanup (p : Program) (c : View) (ρ : Env) (n : Nat) (code : Code) : Prop :=
  ∀ cur k vs name nt, StateAt c cur n ρ →
    ∃ out, StateAt c out n [] ∧
      To p (.live (unwind .ret (code ++ .endCall name .int :: barrier nt k)) vs cur)
        (.live k vs out)

theorem Cleanup.params : Cleanup p c [ds] n [] := by
  intro cur k vs name nt frame
  exact ⟨_,frame.leave,frame.popCall nt⟩

theorem Cleanup.scope (tail : Cleanup p c ρ n code) :
    Cleanup p c (ds :: ρ) n (.leave :: code) := by
  intro cur k vs name nt frame
  obtain ⟨out,g,path⟩ := tail _ k vs name nt frame.leave
  exact ⟨_,g,(To.leave frame.noDtor).trans (To.step rfl rfl path)⟩

theorem Cleanup.pending {s : Stmt} (tail : Cleanup p c ρ n code) :
    Cleanup p c ρ n (.exec s :: code) := tail

theorem Cleanup.again {test : Expr} {step incr : Stmt} (tail : Cleanup p c ρ n code) :
    Cleanup p c ρ n (.again test step incr :: code) := tail

/-- Execution through the return to the original caller. The value is
    pushed onto the caller's own stack. The final frame has no locals. -/
def Finishes (p : Program) (c : View) (ρ : Env) (n cost : Nat) (code : Code)
    (answer : Int) : Prop :=
  ∀ cur k vs name nt, StateAt c cur n ρ →
    ∃ out, StateAt c out cost [] ∧
      To p (.live (code ++ .endCall name .int :: barrier nt k) vs cur)
        (.live k (.num answer :: vs) out)

theorem Finishes.ret (read : Reads p c ρ e (.num x)) (same : x = answer)
    (clean : Cleanup p c ρ n code) :
    Finishes p c ρ n n (.exec (.ret (some e)) :: code) answer := by
  subst x
  intro cur k vs name nt frame
  obtain ⟨_,g,path⟩ := clean cur k (.num answer :: vs) name nt frame
  exact ⟨_,g,(Arguments.ret (read.eval frame)).trans (To.step rfl rfl path)⟩

theorem Finishes.block (body : Finishes p c ([] :: ρ) n cost
    (ss.map Instr.exec ++ .leave :: code) answer) :
    Finishes p c ρ n cost (.exec (.block ss) :: code) answer := by
  intro cur k vs name nt frame
  obtain ⟨_,g,path⟩ := body _ k vs name nt frame.enter
  rw [List.append_assoc] at path
  exact ⟨_,g,Arguments.block.trans path⟩

theorem Finishes.leave (tail : Finishes p c ρ n cost code answer) :
    Finishes p c (ds :: ρ) n cost (.leave :: code) answer := by
  intro cur k vs name nt frame
  obtain ⟨_,g,path⟩ := tail _ k vs name nt frame.leave
  exact ⟨_,g,(To.leave frame.noDtor).trans path⟩

theorem Finishes.setup {s : Stmt}
    (run : Run p c ρ n [s] fun inner t => Finishes p c inner t cost code answer) :
    Finishes p c ρ n cost (.exec s :: code) answer := by
  intro cur k vs name nt frame
  obtain ⟨_,_,_,tail,g,path⟩ := run cur (code ++ .endCall name .int :: barrier nt k) vs frame
  obtain ⟨_,h,done⟩ := tail _ k vs name nt g
  exact ⟨_,h,path.trans done⟩

theorem implementReturns {α : Type} {layout : Layout α} {domain : List Int → α → Prop}
    {slots : Nat → Nat} {result : List Int → α → Int}
    (d : Definition p) (ret : d.fn.result = .int) (direct : isVirtual d.key = false)
    (checked : ∀ (c : View) (x : α), domain c.xs x →
      c.caller.blocks.size + slots c.xs.length ≤ 2^31 →
      let actual := layout c.base c.xs.length x
      d.fn.params = actual.map Arg.param ∧
      actual.head?.map (fun a => a.param.id) ≠ some "this" ∧
      actual.length ≤ slots c.xs.length ∧ Fits (result c.xs x) ∧
      Finishes p c (env actual) actual.length (slots c.xs.length)
        [.exec d.fn.body] (result c.xs x)) :
    Contract p d.key layout domain slots result := by
  intro c x valid room i k vs order stack gathered
  obtain ⟨params,plain,base,fits,run⟩ := checked c x valid room
  obtain ⟨_,frame,entry⟩ := invoke (k := k) (info := i) d _ params ret direct plain c.start
    (by omega) gathered
  obtain ⟨_,g,done⟩ := run _ k vs d.key d.fn.nonThrowing frame
  exact ⟨fits,_,g,entry.trans done⟩

/-- An existential scan succeeds when it stops at a matching element. -/
theorem anyStop {α : Type} (xs : List α) (p : α → Bool) :
    (xs.any p).toNat = if xs.findIdx p < xs.length then 1 else 0 := by
  simp only [List.findIdx_lt_length, ← List.any_eq_true]
  cases xs.any p <;> rfl

/-- A universal scan succeeds when it reaches the end without a miss. -/
theorem allStop {α : Type} (xs : List α) (p : α → Bool) :
    (xs.all p).toNat = if xs.findIdx (fun x => !(p x)) < xs.length then 0 else 1 := by
  simp only [List.findIdx_lt_length, ← List.any_eq_true, ← List.not_all_eq_any_not]
  cases xs.all p <;> rfl

/-- A first stopping index with a result computed from that index.
    The sequence describes what the specification examines. Every
    observation still needs a read proof on the original view. -/
def StopsOn {α : Type} (p : Program) (c : View) (ρ : Env) (n cost : Nat) (code : Code)
    (items : List α) (pred : α → Bool) (result : Nat → Int) : Prop :=
  Finishes p c ρ n cost code (result (items.findIdx pred))

abbrev Stops (p : Program) (c : View) (ρ : Env) (n cost : Nat) (code : Code)
    (pred : Int → Bool) (result : Nat → Int) : Prop :=
  StopsOn p c ρ n cost code c.xs pred result

abbrev AdjacentStops (p : Program) (c : View) (ρ : Env) (n cost : Nat) (code : Code)
    (pred : Int × Int → Bool) (result : Nat → Int) : Prop :=
  StopsOn p c ρ n cost code (c.xs.zip c.xs.tail) pred result

variable {pred : Int → Bool}

theorem Finishes.find (h : Stops p c ρ n cost code pred Int.ofNat) :
    Finishes p c ρ n cost code (c.xs.findIdx pred) := h

theorem Finishes.index (h : Stops p c ρ n cost code pred
    (fun j => if j < c.xs.length then (j : Int) else -1)) :
    Finishes p c ρ n cost code
      (if c.xs.findIdx pred < c.xs.length then (c.xs.findIdx pred : Int) else -1) := h

theorem findFits (xs : List Int) (p : Int → Bool) (limit : xs.length ≤ 2147483647) :
    Fits (xs.findIdx p) := by
  unfold Fits
  have := List.findIdx_le_length (xs := xs) (p := p)
  omega

theorem bitFits (b : Bool) : Fits b.toNat := by
  cases b <;> unfold Fits <;> decide

theorem indexFits (xs : List Int) (p : Int → Bool) (limit : xs.length ≤ 2147483647) :
    Fits (if xs.findIdx p < xs.length then (xs.findIdx p : Int) else -1) := by
  unfold Fits
  split <;> omega

theorem Finishes.any {α : Type} {items : List α} {pred : α → Bool}
    (h : StopsOn p c ρ n cost code items pred
      (fun j => ((if j < items.length then 1 else 0 : Nat) : Int))) :
    Finishes p c ρ n cost code (items.any pred).toNat := by
  rw [anyStop]
  exact h

theorem Finishes.all {α : Type} {items : List α} {pred : α → Bool}
    (h : StopsOn p c ρ n cost code items (fun x => !(pred x))
      (fun j => ((if j < items.length then 0 else 1 : Nat) : Int))) :
    Finishes p c ρ n cost code (items.all pred).toNat := by
  rw [allStop]
  exact h

/-- With a transitive relation, checking each neighboring pair suffices
    to relate every earlier value to every later one. -/
theorem adjacent_iff_pairwise {α : Type} (r : α → α → Prop) [DecidableRel r]
    (trans : ∀ {x y z}, r x y → r y z → r x z) (xs : List α) :
    (xs.zip xs.tail).all (fun p => decide (r p.1 p.2)) = true ↔ xs.Pairwise r := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
        decide_eq_true_eq] at ih ⊢
      rw [ih, List.pairwise_cons (a := x)]
      constructor
      · rintro ⟨xy, rest⟩
        refine ⟨?_, rest⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | h
        · exact xy
        · exact trans xy ((List.pairwise_cons.mp rest).1 z h)
      · exact fun ⟨head, rest⟩ => ⟨head y List.mem_cons_self, rest⟩

theorem adjacentAllPairwise {α : Type} (r : α → α → Prop) [DecidableRel r]
    (trans : ∀ {x y z}, r x y → r y z → r x z) (xs : List α) :
    ((xs.zip xs.tail).all (fun p => decide (r p.1 p.2))).toNat =
      (decide (xs.Pairwise r)).toNat := by
  apply congrArg Bool.toNat
  apply Bool.eq_iff_iff.mpr
  rw [adjacent_iff_pairwise r trans, decide_eq_true_eq]

/-- The pair index is its left endpoint. With fewer than two elements
    there are no pairs and the returned sentinel is the original length. -/
theorem adjacentLength {α : Type} (xs : List α) : (xs.zip xs.tail).length = xs.length - 1 := by
  rw [List.length_zip, List.length_tail, Nat.min_eq_right (Nat.sub_le _ _)]

/-- The right endpoint of the first failing pair is the length of the
    longest ordered prefix. A fully ordered input returns its length. -/
theorem sortedPrefix {α : Type} (r : α → α → Prop) [DecidableRel r]
    (trans : ∀ {x y z}, r x y → r y z → r x z) (bad : α × α → Bool)
    (disagrees : ∀ x y, bad (x,y) = true ↔ ¬r x y) (xs : List α) :
    let j := (xs.zip xs.tail).findIdx bad
    let i := if j < (xs.zip xs.tail).length then j+1 else xs.length
    i ≤ xs.length ∧ (∀ k, k ≤ xs.length → ((xs.take k).Pairwise r ↔ k ≤ i)) ∧
      (∀ h : i < xs.length, 0 < i ∧ ¬r xs[i - 1] xs[i]) := by
  intro j i
  have len := adjacentLength xs
  have good (p : α × α) : decide (r p.1 p.2) = true ↔ bad p = false := by
    obtain ⟨x,y⟩ := p
    rw [decide_eq_true_eq, ← Bool.not_eq_true, disagrees, Decidable.not_not]
  refine ⟨by unfold i; split <;> omega, ?_, ?_⟩
  · intro k hk
    have pairs : (xs.take k).zip (xs.take k).tail = (xs.zip xs.tail).take (k - 1) := by
      apply List.ext_getElem
      · simp only [List.length_zip, List.length_tail, List.length_take]; omega
      · intros; simp only [List.getElem_zip, List.getElem_tail, List.getElem_take]
    rw [← adjacent_iff_pairwise r trans, pairs, List.all_eq_true]
    simp only [good, ← List.findIdx_eq_length, List.findIdx_take, List.length_take]
    unfold i j
    split <;> omega
  · intro h
    have hit : j < (xs.zip xs.tail).length := by unfold i at h; split at h <;> omega
    have atHit := List.findIdx_getElem (w := hit)
    rw [List.getElem_zip, List.getElem_tail, disagrees] at atHit
    simp only [i, ite_eq_left hit, Nat.add_sub_cancel, Nat.zero_lt_succ, true_and]
    exact atHit

theorem adjacentInside {xs : List Int} {pred : Int × Int → Bool} {j : Nat}
    (h : j < (xs.zip xs.tail).findIdx pred) : j + 1 < xs.length := by
  have := Nat.lt_of_lt_of_le h List.findIdx_le_length
  rw [adjacentLength] at this
  omega

theorem adjacentLeftFits (xs : List Int) (pred : Int × Int → Bool) (limit : xs.length ≤ 2147483647) :
    Fits (let j := (xs.zip xs.tail).findIdx pred
          ↑(if j < (xs.zip xs.tail).length then j else xs.length)) := by
  simp only [Fits, adjacentLength]
  split <;> omega

theorem adjacentRightFits (xs : List Int) (pred : Int × Int → Bool) (limit : xs.length ≤ 2147483647) :
    Fits (let j := (xs.zip xs.tail).findIdx pred
          ↑(if j < (xs.zip xs.tail).length then j + 1 else xs.length)) := by
  simp only [Fits, adjacentLength]
  split <;> omega

theorem Finishes.adjacentLeft {pred : Int × Int → Bool} (h : AdjacentStops p c ρ n cost code pred
    (fun j => ↑(if j < (c.xs.zip c.xs.tail).length then j else c.xs.length))) :
    Finishes p c ρ n cost code
      (let j := (c.xs.zip c.xs.tail).findIdx pred
       ↑(if j < (c.xs.zip c.xs.tail).length then j else c.xs.length)) := h

theorem Finishes.adjacentRight {pred : Int × Int → Bool} (h : AdjacentStops p c ρ n cost code pred
    (fun j => ↑(if j < (c.xs.zip c.xs.tail).length then j + 1 else c.xs.length))) :
    Finishes p c ρ n cost code
      (let j := (c.xs.zip c.xs.tail).findIdx pred
       ↑(if j < (c.xs.zip c.xs.tail).length then j + 1 else c.xs.length)) := h

private def stopBody (hit value : Expr) (rest : List Stmt) : Stmt :=
  .block (.branch hit (.block [.ret (some value)]) .skip :: rest)

/-- Before the first hit the remaining distance strictly decreases.
    On a hit the stack still contains the pending body, increment and
    fallback. On exhaustion it contains just the post-loop continuation. -/
theorem Stops.run {α : Type} {items : List α} {pred : α → Bool}
    {test hit value : Expr} {rest : List Stmt} {incr : Stmt}
    {result : Nat → Int} (locals : Nat → List Int)
    (initial : ρ = fill (locals 0) ρ)
    (bound : ∀ j, j ≤ items.findIdx pred →
      Reads p c (fill (locals j) ρ) test (boolean (decide (j < items.length))))
    (check : ∀ j, j ≤ items.findIdx pred → ∀ h : j < items.length,
      Reads p c ([] :: fill (locals j) ρ) hit (boolean (decide (pred items[j] = true))))
    (stop : ∀ j, j < items.length →
      Finishes p c ([] :: fill (locals j) ρ) n n
        (.exec (.block [.ret (some value)]) :: (rest.map Instr.exec ++
          .leave :: .again test (stopBody hit value rest) incr :: code)) (result j))
    (advance : ∀ j, j < items.findIdx pred →
      Run p c ([] :: fill (locals j) ρ) n rest fun inner slots =>
        ∃ ds outer, inner = ds :: outer ∧
          Run p c outer slots [incr] fun ρ' t => ρ' = fill (locals (j+1)) ρ ∧ t = n)
    (exhausted : Finishes p c (fill (locals items.length) ρ) n n code (result items.length)) :
    StopsOn p c ρ n n
      (.exec (.loop test (.block (.branch hit (.block [.ret (some value)]) .skip :: rest))
        incr true) :: code) items pred result := by
  intro cur k vs name nt f
  let tail := code ++ .endCall name .int :: barrier nt k
  let step := stopBody hit value rest
  let after := rest.map Instr.exec ++ .leave :: .again test step incr :: tail
  have go (r j : Nat) (cur : Memory) (rank : j + r = items.findIdx pred)
      (frame : StateAt c cur n (fill (locals j) ρ)) :
      ∃ out, StateAt c out n [] ∧
        To p (.live (loopTest test step incr ++ tail) vs cur)
          (.live k (.num (result (items.findIdx pred)) :: vs) out) := by
    induction r using Nat.strongRecOn generalizing j cur with
    | ind r ih =>
      have before : j ≤ items.findIdx pred := by omega
      have limit := List.findIdx_le_length (xs := items) (p := pred)
      have guardRead := (bound j before).eval frame
      by_cases inside : j < items.length
      · rw [decide_eq_true inside] at guardRead
        suffices path : ∃ out, StateAt c out n [] ∧
            To p (.live (.exec (if pred items[j] = true then
              Stmt.block [.ret (some value)] else .skip) :: after) vs cur.enter)
              (.live k (.num (result (items.findIdx pred)) :: vs) out) by
          obtain ⟨_,g,path⟩ := path
          refine ⟨_,g,(guardRead _ _).trans ((To.choose (b := true) rfl).trans ?_)⟩
          refine To.step (u := .live (.exec (.branch hit (.block [.ret (some value)]) .skip)
            :: after) vs cur.enter) rfl rfl ?_
          exact (branchTo ((check j before inside).eval frame.enter)).trans path
        have same := firstAt pred items j inside before
        by_cases found : pred items[j] = true
        · have done : items.findIdx pred = j := by
            have : ¬j < items.findIdx pred := by simp [← same, found]
            omega
          rw [ite_eq_left found, done]
          obtain ⟨_,g,path⟩ := stop j inside _ k vs name nt frame.enter
          simp only [List.cons_append, List.append_assoc] at path
          exact ⟨_,g,path⟩
        · rw [ite_eq_right found]
          have lt := same.mp (Bool.eq_false_iff.mpr found)
          obtain ⟨mid,_,_,⟨_,_,rfl,update⟩,g,path⟩ :=
            advance j lt _ (.leave :: .again test step incr :: tail) vs frame.enter
          obtain ⟨next,_,_,⟨rfl,rfl⟩,advanced,incPath⟩ :=
            update mid.leave (loopTest test step incr ++ tail) vs g.leave
          obtain ⟨_,g',resume⟩ := ih (r-1) (by omega) (j+1) next (by omega) advanced
          refine ⟨_,g',(Exec.skip _ _).trans (path.trans ((To.leave g.noDtor).trans ?_))⟩
          refine To.step (u := .live (.exec incr :: (loopTest test step incr ++ tail)) vs mid.leave)
            rfl rfl ?_
          exact incPath.trans resume
      · rw [decide_eq_false inside] at guardRead
        have endAt : j = items.length := by omega
        have done : items.findIdx pred = items.length := by omega
        rw [endAt] at frame
        rw [done]
        obtain ⟨_,g,path⟩ := exhausted _ k vs name nt frame
        exact ⟨_,g,(guardRead _ _).trans ((To.choose (b := false) rfl).trans path)⟩
  rw [initial] at f
  obtain ⟨_,g,path⟩ := go _ 0 cur (Nat.zero_add _) f
  exact ⟨_,g,To.step rfl rfl path⟩

/-- C++ walks the right endpoint, one ahead of the logical pair
    index. In particular exhaustion on an empty view leaves the cursor
    at one. Only the fallback is evaluated in that state. -/
theorem AdjacentStops.run {test hit value : Expr} {rest : List Stmt} {incr : Stmt}
    {pred : Int × Int → Bool} {result : Nat → Int} (locals : Nat → List Int)
    (initial : ρ = fill (locals 1) ρ)
    (bound : ∀ j, j ≤ (c.xs.zip c.xs.tail).findIdx pred →
      Reads p c (fill (locals (j+1)) ρ) test (boolean (decide (j+1 < c.xs.length))))
    (check : ∀ j, j ≤ (c.xs.zip c.xs.tail).findIdx pred → ∀ h : j+1 < c.xs.length,
      Reads p c ([] :: fill (locals (j+1)) ρ) hit (boolean (decide (pred (c.xs[j], c.xs[j+1]) = true))))
    (stop : ∀ j, j+1 < c.xs.length →
      Finishes p c ([] :: fill (locals (j+1)) ρ) n n
        (.exec (.block [.ret (some value)]) :: (rest.map Instr.exec ++
          .leave :: .again test (stopBody hit value rest) incr :: code)) (result j))
    (advance : ∀ j, j < (c.xs.zip c.xs.tail).findIdx pred →
      Run p c ([] :: fill (locals (j+1)) ρ) n rest fun inner slots =>
        ∃ ds outer, inner = ds :: outer ∧
          Run p c outer slots [incr] fun ρ' t => ρ' = fill (locals (j+1+1)) ρ ∧ t = n)
    (exhausted : Finishes p c (fill (locals ((c.xs.zip c.xs.tail).length + 1)) ρ) n n code
      (result (c.xs.zip c.xs.tail).length)) :
    AdjacentStops p c ρ n n
      (.exec (.loop test (.block (.branch hit (.block [.ret (some value)]) .skip :: rest))
        incr true) :: code) pred result := by
  refine Stops.run (fun j => locals (j+1)) initial ?_ ?_ ?_ advance exhausted
  · intro j before
    apply Reads.rephrase _ (bound j before)
    rw [adjacentLength]
    omega
  · intro j before inside
    rw [List.getElem_zip, List.getElem_tail]
    exact check j before (by rw [adjacentLength] at inside; omega)
  · intro j inside
    exact stop j (by rw [adjacentLength] at inside; omega)

end Theseus.Framework.Buffer.Scalar
