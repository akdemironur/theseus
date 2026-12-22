import Imported
import Theseus.Framework.Inspect
import Theseus.Framework.ScalarInfer

open Theseus Theseus.Framework
namespace App

def selected := cpp_select% (definition program symbol)
def layout : Buffer.Scalar.Layout Int := Buffer.Scalar.layoutOf selected fun a n k =>
  [.ptr a, .int n, .int k]
def allowed (xs : List Int) (_ : Int) := xs.length ≤ 2147483647
def objective (xs : List Int) (key : Int) := xs.count key

def Claim (p : Program) : Prop :=
  Buffer.Scalar.Contract p symbol layout allowed (fun _ => 5) (fun xs k => objective xs k)

theorem nonempty : allowed [1] 2 := by unfold allowed; decide
theorem boundary : objective [] 7 = 0 ∧ objective [7,1,7] 7 = 2 := by decide

end App
