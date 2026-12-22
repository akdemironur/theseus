import Imported
import Theseus.Framework.Inspect
import Theseus.Framework.ScalarCall

namespace App
open Theseus Framework Framework.Buffer.Scalar Logic

def answer (key : Int) (xs : List Int) := xs.findIdx (fun x => decide (key ≤ x))

def selected := cpp_select% (definition program symbol)

def layout : Layout Int := layoutOf selected fun a n key =>
  [.ptr a, .int n, .int key]

def allowed (xs : List Int) (_ : Int) : Prop :=
  xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·)

def Claim (p : Program) : Prop :=
  Contract p symbol layout allowed (fun _ => 6) (fun xs key => answer key xs)

theorem domainWitness : allowed [2,7,7] 7 ∧ answer 7 [2,7,7] = 1 ∧ answer 7 [] = 0 := by unfold allowed; decide

theorem nonempty : allowed [1] 2 := by unfold allowed; decide
theorem directions : allowed [3] 2 ∧ (1 : Int) < 2 ∧ ¬ (3 : Int) < 2 := by unfold allowed; decide

end App
