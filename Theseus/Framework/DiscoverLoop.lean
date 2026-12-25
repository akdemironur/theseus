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
  let inv : α → PostState := fun s ρ t xs =>
    ann.valid s ∧ ρ = fill (ann.locals s) env ∧ t = ann.slots s ∧ xs = ann.data s
  letI := ann.dec
  have wf := InvImage.wf ann.rank WellFoundedRelation.wf
  refine Runs.iterate inv ann.active _ (fun x P => wf.induction (C := P) x)
    start ⟨initial,locals,cost,content⟩ ?_ ?_ ?_
  · rintro s _ _ _ ⟨valid,rfl,rfl,rfl⟩
    exact guard s valid
  · rintro s _ _ _ ⟨valid,rfl,rfl,rfl⟩ active store cur R k vs w Φ f next
    apply body s valid active _ _ R _ _ _ _ f
    rintro _ _ _ _ _ ⟨t,ok,lt,rfl,rfl,rfl⟩ g
    exact next _ _ _ _ _ ⟨t,lt,ok,rfl,rfl,rfl⟩ g
  · rintro s _ _ _ ⟨valid,rfl,rfl,rfl⟩
    exact exit s valid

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
