import Theseus.Applications.SeekClient.Public

open Theseus Library.Search Logic

-- A legitimate unresolved result stays at the source call as a pure goal.
example {result : Int} (spec : Spec pointer Selection.int4.template) (observation : 1 = result) :
    VerifiedMain pointer (· = result) (fun _ => False) := by
  cpp_client
  change 1 = result
  exact observation

example (law : Spec cursor Selection.uint2.template) (_duplicate : Spec cursor Selection.uint2.template) :
    VerifiedMain cursor (· = 2) (fun _ => False) := by
  fail_if_success (cpp_client; done)
  clear _duplicate
  cpp_client

example (law : Spec pointer Selection.int4.template) (_wrong : Spec pointer Selection.int2.template) :
    VerifiedMain pointer (· = 1) (fun _ => False) := by
  fail_if_success (clear law; cpp_client; done)
  cpp_client

example (law : Spec pointer Selection.int4.template) :
    VerifiedMain pointer (· = 1) (fun _ => False) := by
  fail_if_success have : VerifiedMain pointer (· = 2) (fun _ => False) := by cpp_client
  cpp_client

-- Valid inputs for both arms remain necessary. Even an early return
-- does not justify an incompatible dictionary for the second call.
example (law : Spec Applications.SeekClient.guardedProgram Selection.uint4.template)
    (_wrong : Spec Applications.SeekClient.guardedProgram Selection.int4.template) :
    VerifiedMain Applications.SeekClient.guardedProgram (· = 0) (fun _ => False) := by
  fail_if_success (clear law; cpp_client; done)
  cpp_client
