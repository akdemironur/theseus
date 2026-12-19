import Theseus.Logic.LoopClient
import Theseus.Logic.Link
import Theseus.Logic.PrefixBump

namespace Theseus.Logic

theorem assignment_loop : LoopSyntax bumpMany "bump_many" "bump" := by cpp_check_loop

theorem prefix_loop : LoopSyntax bumpManyPrefix "bump_many" "bump" := by cpp_check_loop

theorem assignment_main : LoopMainSyntax bumpMany "bump_many" 38 2 := by cpp_check_counted_main

theorem prefix_main : LoopMainSyntax bumpManyPrefix "bump_many" 38 2 := by cpp_check_counted_main

theorem assignment_spec : BumpSpec bumpMany := bump_spec many_bump
theorem prefix_spec : BumpSpec bumpManyPrefix := bump_spec prefix_bump

theorem loop_spec : ManySpec bumpMany := many_spec assignment_loop assignment_spec
theorem prefix_loop_spec : ManySpec bumpManyPrefix := many_spec prefix_loop prefix_spec

theorem bumpMany_verified : VerifiedMain bumpMany (· = 42) (fun _ => False) :=
  Linked.link assignment_spec (many_spec assignment_loop) (many_client assignment_main)

theorem bumpManyPrefix_verified : VerifiedMain bumpManyPrefix (· = 42) (fun _ => False) :=
  Linked.link prefix_spec (many_spec prefix_loop) (many_client prefix_main)

end Theseus.Logic
