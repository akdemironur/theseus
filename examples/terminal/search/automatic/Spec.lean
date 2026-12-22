import Imported
import Theseus.Framework.Inspect
import Theseus.Framework.ScalarInfer

open Theseus Theseus.Framework
namespace App

def selected := cpp_select% (definition program symbol)
def layout : Buffer.Scalar.Layout Int := Buffer.Scalar.layoutOf selected fun a n k =>
  [.ptr a, .int n, .int k]
def allowed (xs : List Int) (_ : Int) := xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·)
def objective (xs : List Int) (key : Int) : Nat := xs.findIdx (fun x => decide (key ≤ x))

def Claim (p : Program) : Prop :=
  Buffer.Scalar.Contract p symbol layout allowed (fun _ => 6) (fun xs k => objective xs k)

theorem nonempty : allowed [1] 2 := by unfold allowed; decide

end App
