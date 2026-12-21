import Theseus.Framework.MethodRefinement
import Theseus.Logic.SliceExchange

/-! View laws for a guarded mutation. The payload, physical update,
arithmetic and projection facts are independent of any Program. The
command checks both paths, including refusals, against the selected
function, with the original certified judgment and every argument order. -/
noncomputable section
namespace Theseus.Framework.Invoke
open Logic Logic.Indexed Library.Method Iris Iris.BI
local bi (IProp CppGF)

structure Store {σ : Type} (c : View σ) (β : Type) (before : σ) (x : Int)
    (after : σ) (W : Nat → Prop) (gate : Prop) where
  model : Model c β
  cls : String
  header : Block
  exposed : β → Memory → Arg → Prop
  direct : ∀ {m q}, model.valid m q → Direct m c.loc header cls
  fields : ∀ {m q a}, model.valid m q → Arg.distinct a → exposed q m a
  preserve : ∀ {m}, c.live m → ∀ n, c.live (padded m n)
  arithmetic : β → Prop
  compute : ∀ {m q}, c.live m → model.relates q before → gate → arithmetic q
  access : Memory → β → Block → Prop
  inspect : ∀ {m q γ}, c.live m → model.relates q before → gate →
    iprop(heap γ m ∗ model.resources γ q ⊢ ⌜∃ b, access m q b⌝)
  middle : Memory → β → Block → Memory
  inFrame : ∀ {m q}, model.valid m q → ∀ b, model.valid (middle m q b) q
  out : Memory → β → Block → Memory
  fresh : β → β
  matching : ∀ {q}, model.relates q before → gate → model.relates (fresh q) after
  change : ∀ {m q b}, c.live m → model.valid m q → gate → access m q b →
    c.live (out m q b) ∧ Changes m (out m q b) 2 W ∧
      ∀ γ, iprop(heap γ m ∗ model.resources γ q ⊢ |==>
        (heap γ (out m q b) ∗ model.resources γ (fresh q)))

theorem Store.check {σ β : Type} {c : View σ} {before after : σ} {x : Int} {W : Nat → Prop}
    {gate : Prop} [Decidable gate] {p : Program} {R : GName → Assertion}
    (S : Store c β before x after W gate)
    (d : Definition p)
    (separate : (Arg.val d.argument x).distinct)
    (write : ∀ {m q b},
      Direct m c.loc S.header S.cls → S.model.relates q before → gate →
      S.exposed q m (.val d.argument x) → S.exposed q (S.middle m q b) (.val d.argument x) →
      m.constantFloor = none → S.arithmetic q → S.access m q b →
      MethodRun d c.loc (.val d.argument x) m (S.out m q b) (.num 1))
    (refuse : ∀ {m q},
      Direct m c.loc S.header S.cls → S.model.relates q before → ¬gate →
      S.exposed q m (.val d.argument x) →
      MethodRun d c.loc (.val d.argument x) m (padded m 2) (.num 0)) :
    Indexed.Method p d.key c [.num x] before (if gate then after else before)
      (boolean (decide gate)) 2 W R R Certified := by
  apply Model.verify S.model d (.val d.argument x)
  intro γ m q live rel ready
  have obj := S.direct ready
  have raw := S.fields ready separate
  by_cases h : gate
  · simp only [h,↓reduceIte]
    apply Obligation.inspect (φ := ∃ b, S.access m q b)
    · iintro ⟨W,A,-⟩
      iapply S.inspect live rel h $$ [$W $A]
    rintro ⟨b,hb⟩
    obtain ⟨next,changes,transfer⟩ := S.change live ready h hb
    have step := write obj rel h raw (S.fields (S.inFrame ready b) separate)
      obj.runtime (S.compute live rel h) hb
    refine Obligation.finish step next changes (S.matching rel h) ?_
    iintro ⟨W,A,F⟩
    imod transfer γ $$ [$W $A] with ⟨W,A⟩
    imodintro
    iframe
  · simp only [h,↓reduceIte]
    exact Obligation.kept (refuse obj rel h raw) obj.runtime (S.preserve live _) rel

open Lean Meta Elab Tactic

/-- Expose only the fields of a proof record. Avoid expanding nested
memory objects, payloads and program definitions. -/
private partial def exposeFacts (e : Lean.Expr) (depth : Nat) : TacticM (Array Lean.Expr) := do
  let t ← whnf (← inferType e)
  if t.isAppOf ``And then
    let d+1 := depth | throwError "view conjunction exceeds depth limit"
    return (← exposeFacts (← mkAppM ``And.left #[e]) d) ++
      (← exposeFacts (← mkAppM ``And.right #[e]) d)
  return #[e]

elab "cpp_view_facts " "[" ids:ident,* "]" : tactic => withMainContext do
  let mut terms := #[]
  for id in ids.getElems do
    let e ← getFVarFromUserName id.getId
    terms := terms ++ (← exposeFacts e 24)
  let mut g ← getMainGoal
  for e in terms do
    let t ← inferType e
    let (_,next) ← (← g.assert (← mkFreshUserName `view) t e).intro1P
    g := next
  replaceMainGoal [g]

macro "cpp_guard_store " layout:term:arg " on " d:term:arg : tactic =>
  `(tactic| (
    apply Store.check $layout $d
    case separate => simp only [Arg.distinct]; exact of_decide_eq_true rfl
    case write =>
      intro m q b object relation enabled fields later rt arithmetic access
      cases relation
      cpp_view_facts [fields,later,arithmetic,access]
      cpp_guard_invoke object
      cpp_guard_run
    case refuse =>
      intro m q object relation disabled fields
      cases relation
      cpp_view_facts [fields]
      cpp_guard_invoke object
      cpp_guard_run))

end Theseus.Framework.Invoke
