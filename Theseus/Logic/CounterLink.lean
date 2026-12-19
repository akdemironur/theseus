import Theseus.Logic.CounterMain
import Theseus.Logic.CounterClient
import Theseus.Logic.CounterMethods
import Theseus.Logic.CounterConstructor
import Theseus.Logic.Linking

namespace Theseus.Logic
open Counter

/-- Acyclic linking. The two clients were elaborated in modules that
do not import the constructor, increment or read proof. -/
theorem counter_verified : VerifiedMain counter (· = 42) (fun _ => False) := by
  have methods : ∀ c : Site, IncSpec counter c.view ∧ ReadSpec counter c.view :=
    fun c => ⟨inc_spec c,read_spec c⟩
  exact Linked.link methods
    (fun m => fun c : Site => advance_client (m c).1 (m c).2)
    (fun step => main_client ctor_spec step read_spec)

end Theseus.Logic

noncomputable section
namespace Theseus.Logic.Counter
open Object Iris Iris.BI
local bi (IProp CppGF)

/-- The spatial contract at any live caller, with its arbitrary frame
made explicit. The proof specializes the same abstract client as main. -/
theorem advance_framed (c : Site) (n : Int) (lo : Fits n) (hi : Fits (n+2))
    (γ : GName) (R : Assertion) (i : Info) (k : Code) (vs : Stack) (sc : List Scope)
    (quiet : Ordinary k) (runtime : Runtime sc) (room : c.view.slots + 3 ≤ 2^31) :
    Call γ counter i advance [0] (.loc c.view.loc :: vs) (c.mem n 0 sc)
      iprop(CounterRep γ c n ∗ R) k vs
      (fun e out w => iprop(c.view.post γ (n+2) 3 sc (.num (n+2)) e out w ∗ R)) := by
  cpp_frame (advance_client (inc_spec c) (read_spec c) n lo hi γ i k vs sc quiet runtime room) with R

end Theseus.Logic.Counter
