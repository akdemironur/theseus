import InteractionClient
import InteractionCleanupRun

/-! The same provider selection handles rollback inside copy_and_grow
    and destruction of the caller's vector. All four assemblies invoke
    the same separately checked consumer. -/
namespace GrowthReplay.InteractionLink
open Theseus Library.Mini

theorem direct : Caller.Complete program 42 :=
  InteractionClient.complete @InteractionCleanup.direct @InteractionCleanup.manual

theorem inferredLoop : Caller.Complete program 42 :=
  InteractionClient.complete @InteractionCleanup.inferredLoop @InteractionCleanup.manual

theorem composedCleanup : Caller.Complete program 42 :=
  InteractionClient.complete @InteractionCleanup.composedCleanup @InteractionCleanup.composed

theorem both : Caller.Complete program 42 :=
  InteractionClient.complete @InteractionCleanup.both @InteractionCleanup.composed

theorem directVerified : Logic.VerifiedMain program (· = 42) (fun _ => False) :=
  direct.verified
theorem inferredLoopVerified : Logic.VerifiedMain program (· = 42) (fun _ => False) :=
  inferredLoop.verified
theorem composedCleanupVerified : Logic.VerifiedMain program (· = 42) (fun _ => False) :=
  composedCleanup.verified
theorem bothVerified : Logic.VerifiedMain program (· = 42) (fun _ => False) :=
  both.verified

#print axioms direct
#print axioms directVerified
#print axioms inferredLoop
#print axioms inferredLoopVerified
#print axioms composedCleanup
#print axioms composedCleanupVerified
#print axioms both
#print axioms bothVerified
end GrowthReplay.InteractionLink
