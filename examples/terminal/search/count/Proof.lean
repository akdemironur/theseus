import Spec

namespace App
open Theseus Framework Framework.Buffer.Scalar Logic

abbrev spec := Claim program
cpp_readonly_plan selected

cpp_readonly_prove selected
theorem result : Claim program := by
  cpp_inspect
    | cpp_replay_at [] => cpp_meter exact correct

end App
