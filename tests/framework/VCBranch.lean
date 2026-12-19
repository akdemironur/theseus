import Theseus.Framework.VCMode

namespace Test
open Theseus Framework Framework.Buffer

example {p : Program} {c : Input} {env : Env} {xs : List Int} {used : Nat} {ss : List Stmt}
    {test : Expr} {x y : Stmt} {post : PostState} (path : Prop) [Decidable path]
    (guard : Read p c env xs test (boolean (decide path)))
    (yes : path → Runs p c env used xs (x :: ss) post)
    (no : ¬ path → Runs p c env used xs (y :: ss) post) :
    Runs p c env used xs (.branch test x y :: ss) post := by
  cpp_vc_if path
  cpp_replay "branch.guard" => exact guard
  fail_if_success (cpp_replay "branch.positive" => exact yes); done
  cpp_replay "branch.negative" => exact no
  cpp_replay "branch.positive" => exact yes

end Test
