import Theseus.Framework.ScalarRead

/-! Linear searches need only a prefix of misses. The second operand of
    a short-circuit guard is read only while the current index is valid. -/
namespace Theseus.Framework.Buffer.Scalar
open Logic

theorem firstAt {α : Type} (p : α → Bool) (xs : List α) (i : Nat)
    (inside : i < xs.length) (before : i ≤ xs.findIdx p) :
    p xs[i] = false ↔ i < xs.findIdx p := by
  rw [List.lt_findIdx_iff]
  constructor
  · intro miss
    refine ⟨inside, ?_⟩
    intro j le
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact miss
    · exact List.not_of_lt_findIdx (Nat.lt_of_lt_of_le lt before)
  · rintro ⟨_, all⟩
    exact all i (Nat.le_refl _)

/-- The distance to the first match is positive precisely when the loop
    reads an element and the right operand reports a miss. -/
theorem Reads.scan {p : Program} {c : View} {ρ : Env} {i : Info} {l r : Expr}
    {pred : Int → Bool} {j : Nat} (before : j ≤ c.xs.findIdx pred)
    (bound : Reads p c ρ l (boolean (decide (j < c.xs.length))))
    (miss : ∀ h : j < c.xs.length, Reads p c ρ r (boolean (decide (pred c.xs[j] = false)))) :
    Reads p c ρ (.binary i "&&" l r) (boolean (decide (0 < c.xs.findIdx pred - j))) := by
  rintro _ cur _ frame ⟨rfl, _⟩ k vs
  let branch := Instr.choose i [.eval r] [.push (.num 0)]
  refine To.step (u := .live (.eval l :: branch :: k) vs cur) rfl rfl ?_
  refine (bound.eval frame _ _).trans ?_
  by_cases inside : j < c.xs.length
  · have same : (0 < c.xs.findIdx pred - j) ↔ pred c.xs[j] = false :=
      Nat.sub_pos_iff_lt.trans (firstAt pred c.xs j inside before).symm
    rw [decide_eq_true inside, decide_eq_decide.mpr same]
    exact (To.choose (b := true) rfl).trans ((miss inside).eval frame _ _)
  · have done : ¬0 < c.xs.findIdx pred - j := by
      have := List.findIdx_le_length (xs := c.xs) (p := pred)
      omega
    rw [decide_eq_false inside, decide_eq_false done]
    exact (To.choose (b := false) rfl).trans (Segment.one rfl rfl)

section
-- Both comparisons are known safe at this index. The short-circuit
-- machine still visits the right operand only on the required branch.
variable {p : Program} {c : View} {ρ : Env} {i : Info} {l r : Expr}
  {P Q : Prop} [Decidable P] [Decidable Q]

/-- Transport a read along an independently established equivalence.
    The source expression and its execution remain unchanged. -/
theorem Reads.rephrase (same : P ↔ Q)
    (read : Reads p c ρ l (boolean (decide P))) :
    Reads p c ρ l (boolean (decide Q)) := by
  rw [← decide_eq_decide.mpr same]
  exact read

theorem Reads.negInt {x : Int} (ty : i.ty = .int)
    (operand : Reads p c ρ l (.num x)) (fits : Fits (-x)) :
    Reads p c ρ (.unary i "-" false l) (.num (-x)) := by
  rintro _ cur _ frame ⟨rfl, _⟩ k vs
  refine To.step (u := .live (.eval l :: .unary i "-" false :: k) vs cur) rfl rfl ?_
  refine (operand.eval frame _ _).trans (Segment.one ?_ rfl)
  change [applyUnary i "-" false k (.num x :: vs) cur] = _
  simp [applyUnary, pop, unaryOp, ty, Theseus.checked, Bind.bind, Except.bind,
    Pure.pure, Except.pure, arithmetic_int fits]

theorem Reads.negate (test : Reads p c ρ l (boolean (decide P))) :
    Reads p c ρ (.unary i "!" false l) (boolean (decide (¬ P))) := by
  rintro _ cur _ frame ⟨rfl, _⟩ k vs
  refine To.step (u := .live (.eval l :: .unary i "!" false :: k) vs cur) rfl rfl ?_
  refine (test.eval frame _ _).trans ?_
  rw [decide_not]
  cases decide P <;> exact Segment.one rfl rfl

theorem Reads.both (left : Reads p c ρ l (boolean (decide P)))
    (right : Reads p c ρ r (boolean (decide Q))) :
    Reads p c ρ (.binary i "&&" l r) (boolean (decide (P ∧ Q))) := by
  rintro _ cur _ frame ⟨rfl, _⟩ k vs
  let branch := Instr.choose i [.eval r] [.push (.num 0)]
  refine To.step (u := .live (.eval l :: branch :: k) vs cur) rfl rfl ?_
  refine (left.eval frame _ _).trans ?_
  by_cases h : P
  · have same : P ∧ Q ↔ Q := ⟨And.right, fun q => ⟨h, q⟩⟩
    rw [decide_eq_true h, decide_eq_decide.mpr same]
    exact (To.choose (b := true) rfl).trans (right.eval frame _ _)
  · have stop : ¬(P ∧ Q) := fun pq => h pq.1
    rw [decide_eq_false h, decide_eq_false stop]
    exact (To.choose (b := false) rfl).trans (Segment.one rfl rfl)

theorem Reads.either (left : Reads p c ρ l (boolean (decide P)))
    (right : Reads p c ρ r (boolean (decide Q))) :
    Reads p c ρ (.binary i "||" l r) (boolean (decide (P ∨ Q))) := by
  rintro _ cur _ frame ⟨rfl, _⟩ k vs
  let branch := Instr.choose i [.push (.num 1)] [.eval r]
  refine To.step (u := .live (.eval l :: branch :: k) vs cur) rfl rfl ?_
  refine (left.eval frame _ _).trans ?_
  by_cases h : P
  · have stop : P ∨ Q := Or.inl h
    rw [decide_eq_true h, decide_eq_true stop]
    exact (To.choose (b := true) rfl).trans (Segment.one rfl rfl)
  · have same : P ∨ Q ↔ Q := ⟨fun pq => pq.resolve_left h, Or.inr⟩
    rw [decide_eq_false h, decide_eq_decide.mpr same]
    exact (To.choose (b := false) rfl).trans (right.eval frame _ _)

end

open Logic.Indexed

private def breakBody (hit : Expr) (rest : List Stmt) : Stmt :=
  .block (.branch hit (.block [.brk]) .skip :: rest)

variable {p : Program} {c : View} {ρ : Env} {n : Nat} {test hit : Expr}
    {rest ss : List Stmt} {incr : Stmt} {Q : Env → Nat → Prop}

private theorem jumpTail (k : Code) :
    unwind .brk (rest.map Instr.exec ++ .leave :: k) = .leave :: .jump .brk :: k := by
  induction rest with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Execute the bounds check and the leading break. Only a miss leaves
    the body scope open, with the remaining statements still pending. -/
def BreakTest (p : Program) (c : View) (ρ : Env) (n : Nat)
    (test hit : Expr) (rest : List Stmt) (incr : Stmt) (rank : Nat) : Prop :=
  ∀ cur k vs, StateAt c cur n ρ →
    let body := breakBody hit rest
    let pending := rest.map Instr.exec ++ .leave :: .again test body incr :: k
    To p (.live (loopTest test body incr ++ k) vs cur)
      (if 0 < rank then .live pending vs cur.enter else .live k vs cur)

theorem BreakTest.first {pred : Int → Bool} {j : Nat} (before : j ≤ c.xs.findIdx pred)
    (bound : Reads p c ρ test (boolean (decide (j < c.xs.length))))
    (matchAt : ∀ h : j < c.xs.length,
      Reads p c ([] :: ρ) hit (boolean (decide (pred c.xs[j] = true)))) :
    BreakTest p c ρ n test hit rest incr (c.xs.findIdx pred - j) := by
  intro cur k vs frame
  let body := breakBody hit rest
  let tail := .again test body incr :: k
  let after := rest.map Instr.exec ++ .leave :: tail
  refine (bound.eval frame _ _).trans ?_
  by_cases inside : j < c.xs.length
  · rw [decide_eq_true inside]
    refine (To.choose (b := true) rfl).trans ?_
    refine To.step (u := .live (.exec (.branch hit (.block [.brk]) .skip) :: after) vs cur.enter) rfl rfl ?_
    refine (branchTo ((matchAt inside).eval frame.enter)).trans ?_
    have same := (firstAt pred c.xs j inside before).trans Nat.sub_pos_iff_lt.symm
    by_cases found : pred c.xs[j] = true
    · have done : ¬ 0 < c.xs.findIdx pred - j := fun h => by
        have miss := same.mpr h
        simp [found] at miss
      simp only [ite_eq_left found, ite_eq_right done]
      refine To.step (u := .live (.exec .brk :: .leave :: after) vs cur.enter.enter) rfl rfl ?_
      refine To.step (u := .live (.leave :: .jump .brk :: after) vs cur.enter.enter) rfl rfl ?_
      refine (To.leave frame.enter.enter.noDtor).trans ?_
      refine To.step (u := .live (unwind .brk after) vs cur.enter) rfl rfl ?_
      rw [show unwind .brk after = .leave :: .jump .brk :: tail from jumpTail tail]
      exact (To.leave frame.enter.noDtor).trans (Segment.one rfl rfl)
    · have progress := same.mp (Bool.eq_false_iff.mpr found)
      simp only [ite_eq_right found, ite_eq_left progress]
      exact Exec.skip _ _
  · have done : ¬ 0 < c.xs.findIdx pred - j := by
      have := List.findIdx_le_length (xs := c.xs) (p := pred)
      omega
    simp only [decide_eq_false inside, ite_eq_right done]
    exact To.choose (b := false) rfl

/-- While and for share a loop head. The increment and the proof of
    strict progress are needed only after the leading test misses. -/
theorem Run.breakScan {α : Type} (ann : Loop α) (start : α)
    (initial : ann.valid start)
    (locals : ρ = fill (ann.locals start) ρ) (cost : n = ann.slots start)
    (guard : ∀ s, ann.valid s → BreakTest p c (fill (ann.locals s) ρ)
      (ann.slots s) test hit rest incr (ann.rank s))
    (body : ∀ s, ann.valid s → 0 < ann.rank s →
      Run p c ([] :: fill (ann.locals s) ρ) (ann.slots s) rest
        (fun inner slots => ∃ ds outer, inner = ds :: outer ∧
          Run p c outer slots [incr] fun ρ' t =>
            ∃ u, ann.valid u ∧ ann.rank u < ann.rank s ∧
            ρ' = fill (ann.locals u) ρ ∧ t = ann.slots u))
    (exit : ∀ s, ann.valid s → ann.rank s = 0 →
      Run p c (fill (ann.locals s) ρ) (ann.slots s) ss Q) :
    Run p c ρ n (.loop test (.block (.branch hit (.block [.brk]) .skip :: rest)) incr true :: ss) Q := by
  intro cur k vs f
  let tail := ss.map Instr.exec ++ k
  let step := breakBody hit rest
  have go (r : Nat) (s : α) (cur : Memory) (rank : ann.rank s = r) (valid : ann.valid s)
      (frame : StateAt c cur (ann.slots s) (fill (ann.locals s) ρ)) :
      ∃ out ρ' t, Q ρ' t ∧ StateAt c out t ρ' ∧
        To p (.live (loopTest test step incr ++ tail) vs cur) (.live k vs out) := by
    induction r using Nat.strongRecOn generalizing s cur with
    | ind r ih =>
      have check := guard s valid cur tail vs frame
      dsimp only at check
      by_cases progress : 0 < ann.rank s
      · rw [ite_eq_left progress] at check
        obtain ⟨mid,_,_,⟨_,_,rfl,update⟩,g,path⟩ :=
          body s valid progress _ (.leave :: .again test step incr :: tail) vs frame.enter
        obtain ⟨next,_,_,⟨u,v,lt,rfl,rfl⟩,advanced,incPath⟩ :=
          update mid.leave (loopTest test step incr ++ tail) vs g.leave
        obtain ⟨_,_,_,q,g',resume⟩ := ih _ (by omega : ann.rank u < r) u next rfl v advanced
        refine ⟨_,_,_,q,g',check.trans (path.trans ((To.leave g.noDtor).trans ?_))⟩
        refine To.step (u := .live (.exec incr :: (loopTest test step incr ++ tail)) vs mid.leave)
          rfl rfl ?_
        exact incPath.trans resume
      · rw [ite_eq_right progress] at check
        obtain ⟨_,_,_,q,g,path⟩ := exit s valid (by omega) cur k vs frame
        exact ⟨_,_,_,q,g,check.trans path⟩
  rw [locals,cost] at f
  obtain ⟨_,_,_,q,g,path⟩ := go _ start cur rfl initial f
  exact ⟨_,_,_,q,g,To.step rfl rfl path⟩

end Theseus.Framework.Buffer.Scalar
