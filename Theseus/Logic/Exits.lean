import Theseus.Logic.Action
import Theseus.Logic.Specs

/-! Function invocations resume a live caller with either a value or a
propagating exception. Both continuations recover the same spatial frame.
The callee is responsible for cleanup before either continuation runs. -/
noncomputable section
namespace Theseus.Logic
open Iris Iris.BI
local bi (IProp CppGF)

def exits (normal : Value → Memory → Word → Assertion)
    (raised : ExceptionObject → Memory → Word → Assertion) : Ensures
  | .value r => normal r
  | .raised ex => raised ex
  | _ => fun _ _ => iprop(False)

variable {γ : GName} {p : Program} {i : Info} {name : String} {order : List Nat}
    {args vs : Stack} {m : Memory} {P : Assertion} {k : Code} {w : Word} {Φ : Post}
    {normal : Value → Memory → Word → Assertion}
    {raised : ExceptionObject → Memory → Word → Assertion}

theorem Call.handle (spec : Call γ p i name order args m P k vs (exits normal raised))
    (R : Assertion)
    (onReturn : ∀ r out v, iprop(world γ out ∗ normal r out v ∗ R ⊢
      wp p (resume k vs (.value r) out) (w ++ v) Φ))
    (onThrow : ∀ ex out v, iprop(world γ out ∗ raised ex out v ∗ R ⊢
      wp p (resume k vs (.raised ex) out) (w ++ v) Φ)) :
    world γ m ∗ P ∗ R ⊢ wp p (.live (.invoke i name order :: k) args m) w Φ := by
  apply Triple.use (call_frame spec R)
  intro e out v
  cases e with
  | value r => exact onReturn r out v
  | raised ex => exact onThrow ex out v
  | fall | ret =>
    simp only [exits]
    iintro ⟨-,%bad,-⟩
    contradiction

/-- Split a framed call into its two possible exits, retaining the
result, store and observation word as local proof variables. -/
macro "cpp_exits " rule:term " with " frame:term : tactic =>
  `(tactic| apply Call.handle $rule $frame)

end Theseus.Logic
