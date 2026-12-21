import RankCount
import RankReset
import tests.framework.KernelDeps

/-! Matching is a separate obligation even with opaque evidence of the
    original ranking. These examples keep the translated edits fixed. -/
open Theseus Theseus.Framework.Revalidate

namespace Count.Replay

theorem fromTrace (a : Args) {w : World Args} (ok : Plan.Matches w (prior a)) :
    plan.resolve w = (prior a).answer :=
  (plan.coverage (v := w) (w := world a Pair.a) ok.reads).trans (oldRanking a)

theorem stableChoice (a : Args) :
    plan.resolve (world a Pair.editA) = (prior a).answer :=
  fromTrace a ⟨fixed _ _,rfl,rfl,rfl⟩

/-- Same budget, same table length and same successful candidate at
    ordinal one. The earlier entry is now a better applicable rule. -/
def preferred := {comparison with priority := 100, cost := 1}
def ranked := {policy with rules := [preferred,comparison,increment]}

theorem newPriority (a : Args) :
    ranked.rules[1]? = some comparison ∧ ranked.choose test = some preferred ∧
    ¬Plan.Matches {world a Pair.editA with policy := ranked} (prior a) := by
  refine ⟨rfl,rfl,fun forged => ?_⟩
  have eq := congrArg (fun x : plan.Answer => x.2.2.1.map (·.priority)) (fromTrace a forged)
  have bad : some 100 = some (10 : Nat) := eq
  contradiction

#print axioms fromTrace
#print axioms stableChoice
#print axioms newPriority
end Count.Replay

namespace OwnerReset.Replay

theorem fromTrace (a : Args) {w : World Args} (ok : Plan.Matches w (prior a)) :
    plan.resolve w = (prior a).answer :=
  (plan.coverage (v := w) (w := world a Pair.b) ok.reads).trans (oldRanking a)

theorem stableChoice (a : Args) :
    plan.resolve (world a Pair.editB) = (prior a).answer :=
  fromTrace a ⟨fixed _ _,rfl,rfl,rfl⟩

def omitted := {rule with task := {cleanup with lifetime := []}}
def noCleanup := {cfg with rules := cfg.rules.set 1 omitted}

/-- Same law name, charge, position, and working destructor in the
    program. The candidate has lost the required lifetime effect. -/
theorem lostLifetime (a : Args) :
    noCleanup.rules[1]? = some omitted ∧ omitted.law = rule.law ∧
    omitted.task.slots = rule.task.slots ∧ noCleanup.choose cleanup = none ∧
    ¬Plan.Matches {world a Pair.editB with policy := noCleanup} (prior a) := by
  refine ⟨rfl,rfl,rfl,rfl,fun forged => ?_⟩
  have eq := congrArg (fun x : plan.Answer => x.2.2.2.2.2) (fromTrace a forged)
  have bad : none = some rule := eq
  contradiction

#print axioms fromTrace
#print axioms stableChoice
#print axioms lostLifetime
end OwnerReset.Replay

set_option maxHeartbeats 4000000 in
run_meta do
  let env ← Lean.getEnv
  for (ns,negative) in [(`Count.Replay,`newPriority),(`OwnerReset.Replay,`lostLifetime)] do
    for root in [negative,`stableChoice] do
      Theseus.Tests.checkPass env [ns ++ root] [ns ++ `parent,ns ++ `exchanged]
        [ns ++ `oldRanking,ns ++ `fromTrace,``Plan.coverage]
