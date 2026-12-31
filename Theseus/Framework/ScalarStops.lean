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
theorem anyStop (xs : List Int) (p : Int → Bool) :
    (xs.any p).toNat = if xs.findIdx p < xs.length then 1 else 0 := by
  simp only [List.findIdx_lt_length, ← List.any_eq_true]
  cases xs.any p <;> rfl

/-- A universal scan succeeds when it reaches the end without a miss. -/
theorem allStop (xs : List Int) (p : Int → Bool) :
    (xs.all p).toNat = if xs.findIdx (fun x => !(p x)) < xs.length then 0 else 1 := by
  simp only [List.findIdx_lt_length, ← List.any_eq_true, ← List.not_all_eq_any_not]
  cases xs.all p <;> rfl

/-- A first stopping index with a result computed from that index.
    The predicate comes from the specification, independently of the
    branch test selected in the imported function. -/
def Stops (p : Program) (c : View) (ρ : Env) (n cost : Nat) (code : Code)
    (pred : Int → Bool) (result : Nat → Int) : Prop :=
  Finishes p c ρ n cost code (result (c.xs.findIdx pred))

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

theorem Finishes.any (h : Stops p c ρ n cost code pred
    (fun j => ((if j < c.xs.length then 1 else 0 : Nat) : Int))) :
    Finishes p c ρ n cost code (c.xs.any pred).toNat := by
  rw [anyStop]
  exact h

theorem Finishes.all (h : Stops p c ρ n cost code (fun x => !(pred x))
    (fun j => ((if j < c.xs.length then 0 else 1 : Nat) : Int))) :
    Finishes p c ρ n cost code (c.xs.all pred).toNat := by
  rw [allStop]
  exact h

private def stopBody (hit value : Expr) (rest : List Stmt) : Stmt :=
  .block (.branch hit (.block [.ret (some value)]) .skip :: rest)

/-- Before the first hit the remaining distance strictly decreases.
    On a hit the stack still contains the pending body, increment and
    fallback. On exhaustion it contains just the post-loop continuation. -/
theorem Stops.run {test hit value : Expr} {rest : List Stmt} {incr : Stmt}
    {result : Nat → Int} (locals : Nat → List Int)
    (initial : ρ = fill (locals 0) ρ)
    (bound : ∀ j, j ≤ c.xs.findIdx pred →
      Reads p c (fill (locals j) ρ) test (boolean (decide (j < c.xs.length))))
    (check : ∀ j, j ≤ c.xs.findIdx pred → ∀ h : j < c.xs.length,
      Reads p c ([] :: fill (locals j) ρ) hit (boolean (decide (pred c.xs[j] = true))))
    (stop : ∀ j, j < c.xs.length →
      Finishes p c ([] :: fill (locals j) ρ) n n
        (.exec (.block [.ret (some value)]) :: (rest.map Instr.exec ++
          .leave :: .again test (stopBody hit value rest) incr :: code)) (result j))
    (advance : ∀ j, j < c.xs.findIdx pred →
      Run p c ([] :: fill (locals j) ρ) n rest fun inner slots =>
        ∃ ds outer, inner = ds :: outer ∧
          Run p c outer slots [incr] fun ρ' t => ρ' = fill (locals (j+1)) ρ ∧ t = n)
    (exhausted : Finishes p c (fill (locals c.xs.length) ρ) n n code (result c.xs.length)) :
    Stops p c ρ n n
      (.exec (.loop test (.block (.branch hit (.block [.ret (some value)]) .skip :: rest))
        incr true) :: code) pred result := by
  intro cur k vs name nt f
  let tail := code ++ .endCall name .int :: barrier nt k
  let step := stopBody hit value rest
  let after := rest.map Instr.exec ++ .leave :: .again test step incr :: tail
  have go (r j : Nat) (cur : Memory) (rank : j + r = c.xs.findIdx pred)
      (frame : StateAt c cur n (fill (locals j) ρ)) :
      ∃ out, StateAt c out n [] ∧
        To p (.live (loopTest test step incr ++ tail) vs cur)
          (.live k (.num (result (c.xs.findIdx pred)) :: vs) out) := by
    induction r using Nat.strongRecOn generalizing j cur with
    | ind r ih =>
      have before : j ≤ c.xs.findIdx pred := by omega
      have limit := List.findIdx_le_length (xs := c.xs) (p := pred)
      have guardRead := (bound j before).eval frame
      by_cases inside : j < c.xs.length
      · rw [decide_eq_true inside] at guardRead
        suffices path : ∃ out, StateAt c out n [] ∧
            To p (.live (.exec (if pred c.xs[j] = true then
              Stmt.block [.ret (some value)] else .skip) :: after) vs cur.enter)
              (.live k (.num (result (c.xs.findIdx pred)) :: vs) out) by
          obtain ⟨_,g,path⟩ := path
          refine ⟨_,g,(guardRead _ _).trans ((To.choose (b := true) rfl).trans ?_)⟩
          refine To.step (u := .live (.exec (.branch hit (.block [.ret (some value)]) .skip)
            :: after) vs cur.enter) rfl rfl ?_
          exact (branchTo ((check j before inside).eval frame.enter)).trans path
        have same := firstAt pred c.xs j inside before
        by_cases found : pred c.xs[j] = true
        · have done : c.xs.findIdx pred = j := by
            have : ¬j < c.xs.findIdx pred := by simp [← same, found]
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
        have endAt : j = c.xs.length := by omega
        have done : c.xs.findIdx pred = c.xs.length := by omega
        rw [endAt] at frame
        rw [done]
        obtain ⟨_,g,path⟩ := exhausted _ k vs name nt frame
        exact ⟨_,g,(guardRead _ _).trans ((To.choose (b := false) rfl).trans path)⟩
  rw [initial] at f
  obtain ⟨_,g,path⟩ := go _ 0 cur (Nat.zero_add _) f
  exact ⟨_,g,To.step rfl rfl path⟩

end Theseus.Framework.Buffer.Scalar
