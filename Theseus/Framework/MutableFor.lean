import Theseus.Framework.DiscoverLoop

/-! Rules for mutable loops with a separate increment. The enclosing
    block and initializer use the ordinary scope and declaration rules. -/
namespace Theseus.Framework.Buffer
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α β : Type} {p : Program} {c : Input} {env : Env} {ys : List Int}
  {test : Expr} {step incr : Stmt} {n : Nat} {Q : PostState} {ss : List Stmt}

/-- At `.again`, run the increment in the environment and heap left by
    the body. Test the guard again only after both commands have completed
    and the combined iteration has restored the invariant at a lower rank. -/
theorem Runs.discoverFor [WellFoundedRelation β] (ann : Discovery α β) (start : α)
    (initial : ann.valid start)
    (locals : env = fill (ann.locals start) env)
    (cost : n = ann.slots start) (content : ys = ann.data start)
    (guard : ∀ s, ann.valid s → Read p c (fill (ann.locals s) env) (ann.data s)
      test (boolean (@decide (ann.active s) (ann.dec s))))
    (body : ∀ s, ann.valid s → ann.active s →
      Runs p c (fill (ann.locals s) env) (ann.slots s) (ann.data s) [step]
        (fun ρ t xs => Runs p c ρ t xs [incr] (fun ρ' n' ys' =>
          ∃ u, ann.valid u ∧ WellFoundedRelation.rel (ann.rank u) (ann.rank s) ∧
          ρ' = fill (ann.locals u) env ∧ n' = ann.slots u ∧ ys' = ann.data u)))
    (exit : ∀ s, ann.valid s → ¬ ann.active s →
      Runs p c (fill (ann.locals s) env) (ann.slots s) (ann.data s) ss Q) :
    Runs p c env n ys (.loop test step incr true :: ss) Q := by
  letI := ann.dec
  have wf := InvImage.wf ann.rank WellFoundedRelation.wf
  intro store cur R k vs w Φ f next
  let tail := ss.map Instr.exec ++ k
  apply To.wp (t := .live (loopTest test step incr ++ tail) vs cur)
  · exact Segment.one rfl rfl
  rw [locals,cost] at f
  rw [content]
  clear locals cost content
  induction start using wf.induction generalizing store cur with
  | _ s ih =>
    apply Indexed.inspect Holds.values
    intro vals
    apply To.wp (guard s initial _ _ _ f vals _ _)
    by_cases go : ann.active s
    · rw [decide_eq_true go]
      apply To.wp (To.choose (b := true) rfl)
      apply body s initial go _ _ R (.again test step incr :: tail) _ _ _ f
      intro _ _ _ _ mid update g
      apply To.wp (t := .live (.exec incr :: (loopTest test step incr ++ tail)) vs mid)
      · exact Segment.one rfl rfl
      apply update _ _ R (loopTest test step incr ++ tail) _ _ _ g
      rintro _ _ _ _ _ ⟨u,ok,lt,rfl,rfl,rfl⟩ g'
      exact ih u lt ok _ _ g'
    · rw [decide_eq_false go]
      exact To.wp (To.choose (b := false) rfl) (exit s initial go _ _ _ _ _ _ _ f next)

/-- Specialize the discovery rule to an annotated natural rank. -/
theorem Runs.forLoop (ann : Loop α) (start : α)
    (initial : ann.valid start)
    (locals : env = fill (ann.locals start) env)
    (cost : n = ann.slots start) (content : ys = ann.data start)
    (guard : ∀ s, ann.valid s → Read p c (fill (ann.locals s) env) (ann.data s)
      test (boolean (decide (0 < ann.rank s))))
    (body : ∀ s, ann.valid s → 0 < ann.rank s →
      Runs p c (fill (ann.locals s) env) (ann.slots s) (ann.data s) [step]
        (fun ρ t xs => Runs p c ρ t xs [incr] (fun ρ' n' ys' =>
          ∃ u, ann.valid u ∧ ann.rank u < ann.rank s ∧
          ρ' = fill (ann.locals u) env ∧ n' = ann.slots u ∧ ys' = ann.data u)))
    (exit : ∀ s, ann.valid s → ann.rank s = 0 →
      Runs p c (fill (ann.locals s) env) (ann.slots s) (ann.data s) ss Q) :
    Runs p c env n ys (.loop test step incr true :: ss) Q := by
  let plan : Discovery α Nat := ⟨ann.valid,ann.slots,ann.locals,ann.data,
    fun s => 0 < ann.rank s,fun _ => inferInstance,ann.rank⟩
  exact Runs.discoverFor plan start initial locals cost content guard body
    (fun s h stop => exit s h (Nat.eq_zero_of_not_pos stop))

macro "cpp_range_for " ann:term:arg start:term:arg : tactic =>
  `(tactic| (
    apply Runs.forLoop $ann $start
    all_goals try rfl))

section Postfix
variable {i h : Info} {id : String} {d : Binding} {x : Int}

/-- A postfix increment used as a statement discards the previous value. -/
theorem Runs.postIncrease (hit : resolve env id = some d)
    (ty : d.ty = .int) (old : d.val = some (.num x)) (result : i.ty = .int)
    (room : Fits (x+1))
    (rest : Runs p c (assign env d.pos (.num (x+1))) n ys ss Q) :
    Runs p c env n ys (.eval (.unary i "++" true (.var h id)) :: ss) Q :=
  prepend (fun _ _ f _ => f.modify hit ty old fun loc slot =>
    Exec.discard (Eval.inc (post := true) loc result slot.modifiable
      (slot.load (by intro h; cases h)) room (slot.write _))) rest

theorem Runs.postDecrease (hit : resolve env id = some d)
    (ty : d.ty = .int) (old : d.val = some (.num x)) (result : i.ty = .int)
    (room : Fits (x-1))
    (rest : Runs p c (assign env d.pos (.num (x-1))) n ys ss Q) :
    Runs p c env n ys (.eval (.unary i "--" true (.var h id)) :: ss) Q :=
  prepend (fun _ _ f _ => f.modify hit ty old fun loc slot =>
    Exec.discard (Eval.dec (post := true) loc result slot.modifiable
      (slot.load (by intro h; cases h)) room (slot.write _))) rest

macro "cpp_range_postfix" : tactic =>
  `(tactic| (
    first | apply Runs.postIncrease | apply Runs.postDecrease
    case hit => cpp_range_hit
    case ty => rfl
    case old => rfl
    case result => rfl))

end Postfix
end Theseus.Framework.Buffer
