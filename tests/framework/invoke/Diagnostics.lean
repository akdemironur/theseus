import Theseus.Applications.OwnerRegistration
import Theseus.Library.Unique.ProgramB
import Theseus.Framework.InvokeDiagnose
namespace InvokeCases.Diagnostics
open Theseus Theseus.Library Theseus.Library.Unique Theseus.Framework.Automatic
open Theseus.Applications.Owning

def site : Stmt :=
  match statements programB with
  | [.attempt (.block ss) _] => ss[7]?.getD .skip
  | _ => .skip

def target (V : View) (n : Nat) (a : Holding) :=
  Command (interface V) programB [⟨⟨"d6",1,2⟩,a⟩] n site
    [⟨⟨"d8",n,n+3⟩,a⟩,⟨⟨"d6",1,2⟩,none⟩] 6


#cpp_probe_command A : ∀ {V : View}, Spec programB V → ∀ n a, target V n a

attribute [-cpp_operation] Theseus.Applications.Owning.take
#cpp_probe_command B : ∀ {V : View}, Spec programB V → ∀ n a, n+6 ≤ 2^31 → target V n a

attribute [cpp_operation] Theseus.Applications.Owning.take
#cpp_probe_command C : ∀ {V : View}, Spec programB V → ∀ n a, n+6 ≤ 2^31 → target V n a

theorem repaired {V : View} (api : Spec programB V) (n : Nat) (a : Holding)
    (space : n+6 ≤ 2^31) : target V n a := by
  unfold target
  cpp_automatic_run
  cpp_report
  cpp_replay "root" => exact space

end InvokeCases.Diagnostics
