import Theseus.Framework.Client
import Theseus.Framework.Projection

/-! A program may rely on two contracts sharing an abstract representation.
An installation supplies the required second contract, parameter extraction
and a derivation of the caller from both laws. -/
namespace Theseus.Framework.Companion
open Logic

class Interface {ι : Type} (C : Program → ι → Prop) where
  Extra : Type
  companion : Program → ι → Extra → Prop
  Arguments : Type
  inspect : Program → Part.Query Arguments
  site : Arguments → String
  answer : Arguments → Int
  accepts : Arguments → Bool
  Entry : Program → Arguments → Prop
  prove : ∀ {p i j q}, Entry p q → accepts q = true → C p i → companion p i j →
    VerifiedMain p (· = answer q) (fun _ => False)

variable {ι : Type} {p : Program} {i : ι} {C : Program → ι → Prop} [api : Interface C]

def read (S : Program → ι → Prop) [law : Interface S] (program : Program) :
    Part.Query law.Arguments := law.inspect program

def requires (_ : C p i) (j : api.Extra) := api.companion p i j

def position (_ : C p i) (q : api.Arguments) := api.site q

theorem verify {z : Int} (contract : C p i) (j : api.Extra) (second : api.companion p i j)
    (q : api.Arguments) (entry : api.Entry p q)
    (precondition : api.accepts q = true) (answer : api.answer q = z) :
    VerifiedMain p (· = z) (fun _ => False) := by
  subst z
  exact api.prove entry precondition contract second

end Theseus.Framework.Companion
