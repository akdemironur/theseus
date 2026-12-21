import Theseus.Framework.RangeMode

/-! A loop may exit at any rank. Its evaluated guard decides activity.
Every completed active iteration must decrease a well-founded measure. -/
namespace Theseus.Framework.Buffer
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Discovery (α β : Type) where
  valid : α → Prop
  slots : α → Nat
  locals : α → List Int
  data : α → List Int
  active : α → Prop
  dec : ∀ s, Decidable (active s)
  rank : α → β

variable {α β : Type} {p : Program} {c : Input} {env : Env} {ys : List Int}
  {test : Expr} {step : Stmt} {n : Nat} {Q : PostState} {ss : List Stmt}

/-- The exit continuation keeps the ordinary indexed heap, data and caller
frame. The guard is evaluated again after the loop's skip instruction. -/
theorem Runs.discover [WellFoundedRelation β] (ann : Discovery α β) (start : α)
    (initial : ann.valid start)
    (locals : env = fill (ann.locals start) env)
    (cost : n = ann.slots start) (content : ys = ann.data start)
    (guard : ∀ s, ann.valid s → Read p c (fill (ann.locals s) env) (ann.data s)
      test (boolean (@decide (ann.active s) (ann.dec s))))
    (body : ∀ s, ann.valid s → ann.active s →
      Runs p c (fill (ann.locals s) env) (ann.slots s) (ann.data s) [step]
        (fun ρ' n' ys' => ∃ t, ann.valid t ∧ WellFoundedRelation.rel (ann.rank t) (ann.rank s) ∧
          ρ' = fill (ann.locals t) env ∧ n' = ann.slots t ∧ ys' = ann.data t))
    (exit : ∀ s, ann.valid s → ¬ ann.active s →
      Runs p c (fill (ann.locals s) env) (ann.slots s) (ann.data s) ss Q) :
    Runs p c env n ys (.loop test step .skip true :: ss) Q := by
  intro store cur R k vs w Φ f next
  let tail := ss.map Instr.exec ++ k
  apply To.wp (t := .live (loopTest test step .skip ++ tail) vs cur)
  · exact Segment.one rfl rfl
  suffices walk : ∀ s, ann.valid s → ∀ store cur,
      Frame c.caller store cur c.base (ann.slots s) (fill (ann.locals s) env) →
      (Holds c (ann.data s) store ∗ R ⊢ wp p (.live (loopTest test step .skip ++ tail) vs cur) w Φ) by
    rw [locals, cost] at f
    rw [content]
    exact walk start initial store cur f
  intro s
  induction s using (InvImage.wf ann.rank WellFoundedRelation.wf).induction with
  | h s ih =>
    intro valid store cur frame
    apply Indexed.inspect Holds.values
    intro vals
    apply To.wp (guard s valid _ _ _ frame vals _ _)
    letI := ann.dec s
    by_cases active : ann.active s
    · rw [decide_eq_true active]
      apply To.wp (To.choose (b := true) rfl)
      apply body s valid active _ _ R (.again test step .skip :: tail) _ _ _ frame
      rintro _ _ _ store' cur' ⟨t,ok,smaller,rfl,rfl,rfl⟩ frame'
      apply To.wp _ (ih t smaller ok store' cur' frame')
      refine To.step (u := .live (.exec .skip :: (loopTest test step .skip ++ tail)) vs cur')
        rfl rfl ?_
      exact Exec.skip _ _
    · rw [decide_eq_false active]
      exact To.wp (To.choose (b := false) rfl) (exit s valid active _ _ _ _ _ _ _ frame next)

theorem Discovery.natRank {t s : Nat} : WellFoundedRelation.rel t s ↔ t < s :=
  Iff.rfl

theorem Discovery.lexRank {t s : Nat × Nat} :
    WellFoundedRelation.rel t s ↔ t.1 < s.1 ∨ t.1 = s.1 ∧ t.2 < s.2 :=
  Prod.lex_def

/-- Close strict descent for the standard natural or lexicographic order. -/
macro "cpp_discover_rank" : tactic =>
  `(tactic| focus
    first | apply Discovery.natRank.mpr | apply Discovery.lexRank.mpr
    try dsimp
    omega)

end Theseus.Framework.Buffer
