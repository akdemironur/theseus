import Theseus.Framework.SelectionMode
import Theseus.Logic.GuardSpec

/-! The launch construction and release interfaces reside alongside their
old proofs. State their propositions over the shared caller model here.
The compatibility test checks equality of both interfaces. -/
noncomputable section
namespace Theseus.Applications.Restoration
open Logic Logic.Guard Framework Iris Iris.BI
local bi (IProp CppGF)

def attempt := cpp_select% (definition restore fn)
def statements : List Stmt :=
  match attempt.fn.body with
  | .block ss => ss
  | _ => []

def entering (c : Caller) (n a b : Int) : Memory :=
  ⟨#[none,some (c.cell n),c.left,c.right,some (integer a),some (integer b)],
    params :: c.scopes⟩

def guardOwn (γ : GName) (m : Memory) (n : Int) : Assertion := iprop(
  ⌜Obligation m n⌝ ∗ point γ saved localLayout.copyGeneration n)

def Constructor : Prop :=
  ∀ c n a b k vs,
    To restore (.live (.exec statements[0]! :: k) vs (entering c n a b).enter)
      (.live k vs (constructed c n a b)) ∧
    Obligation (constructed c n a b) n

def Destructor : Prop :=
  ∀ c n a b v u k vs, Obligation (owed c n a b v u) n →
    Segment restore (.live (.destroy dtor (.loc obj) :: k) vs (owed c n a b v u))
      (.live k vs (destroyed c n a b v u)) [event] ∧
    (destroyed c n a b v u).load (.loc x) = .ok (.num n)

def ConstructorSpec : Prop :=
  ∀ γ c n a b k vs,
    Action γ restore (.live (.exec statements[0]! :: k) vs (entering c n a b).enter)
      (entering c n a b).enter (point γ x c.generation n)
      k vs .fall (constructed c n a b) []
      iprop(point γ x c.generation n ∗ guardOwn γ (constructed c n a b) n)

def DestructorSpec : Prop :=
  ∀ γ c n a b v u k vs,
    Action γ restore (.live (.destroy dtor (.loc obj) :: k) vs (owed c n a b v u))
      (owed c n a b v u)
      iprop(point γ x c.generation v ∗ guardOwn γ (owed c n a b v u) n)
      k vs .fall (destroyed c n a b v u) [event] (point γ x c.generation n)

end Theseus.Applications.Restoration
