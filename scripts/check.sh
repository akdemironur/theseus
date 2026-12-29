#!/usr/bin/env bash
# Build, audit, and run deterministic checks. Pass --fuzz for the differential suite.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build Theseus.Framework Theseus.Applications.ReferenceClientAdapter \
  Theseus.Applications.PenaltyClient Theseus.Applications.DialClient \
  Theseus.Applications.ReferenceDirect Theseus.Applications.DialDirect \
  Theseus.Applications.SignedDirect Theseus.Applications.AwardClient Theseus.Applications.SignedClient
lake env lean tests/framework/Effect.lean
lake env lean tests/framework/Client.lean
# Check open clients in an environment with no implementation proofs.
lake build Theseus.Applications.CellClient Theseus.Applications.StrideClient Theseus.Applications.ReverseCaller
lake env lean tests/framework/Scoped.lean
lake build Theseus.Library.Concurrent.FifoClient Theseus.Library.Concurrent.CellClient \
  Theseus.Library.Mini.Client Theseus.Library.Mini.HistoryClient \
  Theseus.Library.Mini.HistoryExchange Theseus.Library.Mini.FailureObserved \
  Theseus.Library.Tutorial.Client Theseus.Library.Ring.MixedSources \
  Theseus.Library.Ring.MixedHistory Theseus.Library.Mini.ClientTests \
  Theseus.Library.Mini.ClientStart Theseus.Library.Mini.ClientSave Theseus.Library.Mini.RelocateAPI \
  Theseus.Library.RefArray.Client Theseus.Library.Ring.History Theseus.Library.Mini.GrowAPI \
  Theseus.Library.Mini.TrackedMoveAPI Theseus.Library.RefArray.Trace Theseus.Library.Ring.IteratorCreation Theseus.Library.Mini.GrowModel \
  Theseus.Library.RefArray.Model Theseus.Library.Mini.GrowthAPI Theseus.Library.Mini.MoveAPI \
  Theseus.Library.Ring.IteratorContract Theseus.Library.Mini.AppendAPI Theseus.Library.Mini.DestroyAPI Theseus.Library.Search.Client \
  Theseus.Library.Ring.LiteralPush Theseus.Library.Mini.TrackedCreate Theseus.Library.Mini.RemoveAPI Theseus.Library.Search.Contract \
  Theseus.Library.Ring.Client Theseus.Library.Mini.Create Theseus.Library.Mini.NoGrowth \
  Theseus.Library.Mini.TrackedAPI Theseus.Library.Mini.PlanAPI Theseus.Library.Mini.Read \
  Theseus.Library.Unique.Client Theseus.Library.IntList.Trace Theseus.Library.IntList.Client \
  Theseus.Library.Dynamic.Client Theseus.Library.Queue.ClientA Theseus.Library.Queue.ClientB \
  Theseus.Library.Queue.Frame Theseus.Library.Reverse.Client Theseus.Library.Reverse.ClientGenerated \
  Theseus.Logic Theseus.Logic.Reference Theseus.Logic.LoopClient \
  Theseus.Logic.CounterClient Theseus.Logic.CounterMain Theseus.Logic.RestoreClient
lake build Theseus.Framework.Automatic.Mode Theseus.Framework.BoundaryMode Theseus.Framework.Automatic.Series \
  Theseus.Framework.Automatic.Inside Theseus.Framework.DischargePlan Theseus.Framework.DiscoverFailure \
  Theseus.Framework.EmptyMode Theseus.Framework.MutableBridge Theseus.Framework.ScalarPack \
  Theseus.Framework.JointLoop Theseus.Framework.Transport Theseus.Framework.Revalidate Theseus.Framework.Pure
lake env lean tests/LogicClients.lean
lake env lean tests/LogicInterface.lean
lake env lean tests/Indexed.lean
sha256sum -c --quiet docs/LogicVersion.sha256
lake build theseus Theseus
python3 -B scripts/clauses.py --test
python3 -B tests/repairability/check.py
python3 -B examples/terminal/search/invariant/run.py
python3 -B examples/terminal/search/discovery/run.py
python3 -B examples/terminal/search/discovery/run.py --target binary
python3 -B examples/terminal/search/discovery/run.py --target ends
python3 -B tests/interface/ends.py
python3 -B tests/interface/replay.py
.lake/build/bin/theseus import tests/framework/signed.cpp Theseus/Applications/SignedProgram.lean --name Theseus.Applications.signedProgram
python3 tests/framework_measure.py
python3 -B tests/framework_cost.py
python3 -B tests/framework_replay.py
python3 -B tests/framework_snapshot.py
python3 -B tests/framework_accept.py
python3 -B tests/framework_campaign.py
python3 tests/framework_audit.py
lake build Theseus.Applications.ChainResult
lake build Theseus.Applications.ChainCallerCompat Theseus.Applications.ChainCallerExact
lake env lean tests/framework/Chain.lean
lake build Theseus.Applications.ReverseOriginalLink Theseus.Applications.QueueOriginalLink Theseus.Applications.SeekOriginalLink Theseus.Applications.ChainOriginalLink
lake build Theseus.Applications.OwnerLaunch
lake env lean tests/framework/Cycle.lean
lake env lean tests/framework/OwnerLaunchControls.lean
lake build Theseus.Applications.ChainCallerRegister Theseus.Applications.OwnerRegistration \
  Theseus.Applications.Owner Theseus.Applications.ChainAPI Theseus.Library.Unique.EventWitness \
  Theseus.Library.Dynamic.EventWitness Theseus.Library.Execution
python3 -B tests/framework_gates.py
lake env lean tests/framework/Matched.lean
lake build Theseus.Applications.AbortExact
for fixture in strict permitted gate declined; do
    .lake/build/bin/theseus import "tests/framework/$fixture.cpp" \
        "Theseus/Applications/Stop${fixture^}.lean" --name "Theseus.Applications.Stop.$fixture"
done
lake build Theseus.Applications.StopExact
lake build Theseus.Applications.ConversionLink Theseus.Applications.ConversionWitness
lake env lean tests/framework/StopControls.lean
lake build Theseus.Applications.RestoreCompare Theseus.Applications.RestoreExact
.lake/build/bin/theseus import tests/framework/history_guard.cpp Theseus/Applications/HistoryGuard.lean --name Theseus.Applications.historyGuard --link examples/library/mini_vector.hpp --include examples/library
lake build Theseus.Applications.SeriesResults Theseus.Applications.ReusingResult
lake env lean tests/framework/Sites.lean
lake env lean tests/framework/HistoryClient.lean
lake env lean tests/framework/HistoryInterface.lean
lake env lean tests/framework/Reusing.lean
lake build Theseus.Framework.VCMode
lake env lean tests/framework/VCBranch.lean
python3 -B tests/framework_conditions.py
lake build Theseus.Framework.WhileMode Theseus.Applications.Seek.Traversal \
  Theseus.Applications.Seek.Selected Theseus.Applications.ChainAccess Theseus.Library.IntList.Library
python3 -B tests/framework_while.py
lake build Theseus.Framework.CountedMode Theseus.Library.Execution
python3 -B tests/framework_counted.py
lake build Theseus.Framework.RenewalMode Theseus.Framework.BranchVC
python3 -B tests/framework_branch_vcs.py
python3 -B fuzz/renewals.py --fixture
lake build theseus Theseus.Framework Theseus.Framework.VCMode Theseus.Library.Execution Theseus.Logic
bash tests/framework_driver.sh
python3 -B tests/stress_controls.py
lake build Theseus.Applications.Seek.Implementation Theseus.Applications.Seek.ImplementationAt
lake env lean tests/framework/SearchBody.lean
.lake/build/bin/theseus import tests/framework/search_guarded.cpp Theseus/Applications/SeekGuarded.lean --name Theseus.Applications.SeekClient.guardedProgram --link examples/library/search.hpp --include examples/library --instantiate examples/library/search_selection.cpp
lake build Theseus.Applications.SeekResults
lake env lean tests/framework/SearchInterface.lean
lake env lean tests/framework/SearchClient.lean
python3 -B tests/framework_search_sites.py
lake build Theseus.Applications.Slots.Selected Theseus.Library.RefArray.Methods
lake env lean tests/framework/Slots.lean
lake build Theseus.Applications.Mixed.Link Theseus.Applications.Mixed.Witness
lake env lean tests/framework/Union.lean
lake env lean tests/framework/Deferred.lean
lake env lean tests/framework/Mixed.lean
lake build Theseus.Applications.Mixed.ClassLink
lake env lean tests/framework/PublicClass.lean
python3 -B tests/framework_replay_goals.py
lake build Theseus.Framework.Automatic.Together
python3 -B tests/framework_together.py
python3 -B tests/framework_series.py
python3 -B tests/framework_slot_sites.py
lake build Theseus.Applications.OwnerClientCompat Theseus.Applications.OwnerExact Theseus.Applications.RemitExact
lake build Theseus.Applications.OwnerCompat
lake build Theseus.Applications.QueueResults
lake env lean tests/framework/QueueInterface.lean
lake build Theseus.Applications.QueueCallerResults
lake env lean tests/framework/QueueOpen.lean
lake build Theseus.Applications.GrowthLink
lake env lean tests/framework/GrowthInterface.lean
lake env lean tests/framework/Compatibility.lean
lake env lean tests/framework/Cleanup.lean
lake env lean tests/framework/Spatial.lean
lake env lean tests/framework/RangeInterface.lean
lake env lean tests/framework/RangeOpen.lean
python3 tests/framework_range.py
.lake/build/bin/theseus import tests/framework/stride.hpp Theseus/Applications/StrideHeader.lean --name Theseus.Applications.Stride.library --library
.lake/build/bin/theseus import tests/framework/stride.cpp Theseus/Applications/StrideProgram.lean --name Theseus.Applications.Stride.program --link tests/framework/stride.hpp --external _Z10enter_roomv --external _Z9exit_roomv --external _Z11launch_tickRi --external _Z11launch_pairRi --external _Z9wait_tickv --external _Z9wait_pairv
lake env lean tests/framework/ScopedInterface.lean
lake env lean tests/framework/RestoreInterface.lean
python3 tests/axiom_report.py
lake env lean tests/Audit.lean | python3 scripts/audit.py
python3 scripts/logic_signatures.py | diff -u docs/LogicSignatures.md -
lake env lean tests/LogicDependencies.lean
python3 -B scripts/framework_surface.py
python3 -B tests/framework_surface.py
lake env lean tests/LifetimeDependencies.lean
lake env lean tests/LifetimeChecks.lean
lake env lean -DwarningAsError=true tests/LedgerCall.lean
lake env lean tests/Choices.lean
lake env lean tests/lifetime.lean
lake env lean tests/owned.lean
lake env lean tests/memory.lean
lake env lean tests/float.lean
lake env lean tests/concurrency.lean
lake env lean --run tests/frontend.lean
python3 scripts/logic_fixtures.py
python3 tests/logic_fixtures.py
python3 tests/library_probes.py
python3 tests/framework_import.py
python3 tests/header_import.py
python3 tests/queue_import.py
python3 tests/parallel_import.py
python3 tests/cell_import.py
lake env lean tests/CellRun.lean
lake env lean tests/ConcurrentFIFO.lean
lake env lean tests/ConcurrentRuns.lean
lake env lean tests/InventoryWitness.lean
lake env lean tests/MiniExchange.lean
lake env lean tests/MiniExchangeUse.lean
lake env lean tests/MiniFailureIndex.lean
lake env lean tests/MiniHighWater.lean
lake env lean tests/MiniHistory.lean
lake env lean tests/MiniHistoryUse.lean
lake env lean tests/QueueCertified.lean
lake env lean tests/QueuePair.lean
lake env lean tests/RingMixedSources.lean
lake env lean tests/ThreadMachine.lean
lake env lean tests/ThreadWP.lean
lake env lean tests/QueueModel.lean
lake env lean tests/Method.lean
lake env lean tests/QueueContract.lean
lake env lean tests/QueueLayout.lean
lake env lean tests/QueueCalls.lean
lake env lean tests/QueueMethods.lean
lake env lean tests/Batch.lean
lake env lean tests/QueueConstructor.lean
lake env lean tests/QueueDestruction.lean
lake env lean tests/QueueHistory.lean
lake env lean tests/QueueLink.lean
lake env lean tests/Subscript.lean
lake env lean tests/Slice.lean
lake env lean tests/Dynamic.lean
lake env lean tests/DynamicRules.lean
lake env lean tests/DynamicLink.lean
lake env lean tests/DynamicRollback.lean
python3 tests/dynamic.py
python3 tests/unique.py
.lake/build/bin/theseus import examples/library/unique_int.hpp Theseus/Library/Unique/Library.lean --name Theseus.Library.Unique.library --library
lake env lean tests/UniqueLayout.lean
lake env lean tests/UniqueOwnership.lean
lake env lean tests/UniqueCalls.lean
lake env lean tests/UniqueAssignment.lean
lake env lean tests/UniqueMethods.lean
lake env lean tests/UniqueDestruction.lean
lake env lean tests/UniqueCleanup.lean
lake env lean tests/UniqueConstructor.lean
lake env lean tests/UniqueLink.lean
lake env lean tests/PointerTable.lean
lake env lean tests/ListConstructor.lean
lake env lean tests/ListDestruction.lean
lake env lean tests/ListLink.lean
.lake/build/bin/theseus import examples/library/unique_a.cpp Theseus/Library/Unique/ProgramA.lean --name Theseus.Library.Unique.programA --link examples/library/unique_int.hpp
.lake/build/bin/theseus import examples/library/unique_b.cpp Theseus/Library/Unique/ProgramB.lean --name Theseus.Library.Unique.programB --link examples/library/unique_int.hpp
python3 tests/list_import.py
lake env lean tests/PointerBatch.lean
lake env lean tests/MiniRead.lean
lake env lean tests/MiniObservers.lean
lake env lean tests/MiniCharge.lean
lake env lean tests/CatchBlock.lean
lake env lean tests/MiniPreallocate.lean
lake env lean tests/MiniPushRun.lean
lake env lean tests/MiniPushUse.lean
lake env lean tests/MiniRelocateLoop.lean
lake env lean tests/MiniRelocateUse.lean
lake env lean tests/MiniReserveRun.lean
lake env lean tests/MiniTrackedMoves.lean
lake env lean tests/MiniGrowLast.lean
lake env lean tests/MiniGrowRun.lean
lake env lean tests/MiniGrowUse.lean
lake env lean tests/MiniLocals.lean
lake env lean tests/MiniGrowPrefix.lean
lake env lean tests/MiniGrowRollback.lean
lake env lean tests/MiniTransfers.lean
lake env lean tests/MiniGrowthUse.lean
lake env lean tests/MiniAssignment.lean
lake env lean tests/MiniMoveUse.lean
lake env lean tests/MiniCopy.lean
lake env lean tests/MiniGrowFrame.lean
lake env lean tests/ScalarCleanup.lean
lake env lean tests/MiniDestroyUse.lean
lake env lean tests/MiniGrowthAbort.lean
lake env lean tests/MiniAppend.lean
lake env lean tests/MiniAppendUse.lean
lake env lean tests/MiniRemoval.lean
lake env lean tests/MiniClear.lean
lake env lean tests/MiniRemoveUse.lean
lake env lean tests/MiniTracked.lean
lake env lean tests/MiniConstruct.lean
lake env lean tests/MiniCreateUse.lean
lake env lean tests/MiniNoGrow.lean
lake env lean tests/MiniReserveUse.lean
lake env lean tests/MiniDelete.lean
lake env lean tests/MiniStorage.lean
lake env lean tests/MiniLayout.lean
lake env lean tests/MiniPlan.lean
python3 tests/mini_import.py
python3 tests/search_import.py
python3 tests/ref_array_import.py
python3 tests/ring_import.py
lake build Theseus.Applications.CircularResults Theseus.Applications.CircularOriginalLink
lake env lean tests/framework/CircularOpen.lean
python3 -B tests/framework_fixed_clients.py
lake env lean tests/ReverseInvariant.lean
lake env lean tests/ReverseSteps.lean
lake env lean tests/ReverseCall.lean
lake env lean tests/ReverseLink.lean
.lake/build/bin/theseus import examples/library/reverse.cpp Theseus/Library/Reverse/Program.lean --name Theseus.Library.Reverse.program
python3 scripts/logic_tutorial.py
python3 scripts/fixtures.py
python3 tests/fixtures.py
python3 tests/cli.py
python3 tests/explore.py
python3 tests/coverage_check.py
if [[ ${1:-} == --fuzz ]]; then
  # Measure the separate scheduler suite before the final sequential rule trace.
  cargo test --manifest-path fuzz/Cargo.toml --locked --test concurrent __ephyra_check -- --ignored --nocapture
  THESEUS_FIFO="$PWD/fuzz/fifo-runner" cargo test --manifest-path fuzz/Cargo.toml --locked --test concurrent -- --test-threads=1 --nocapture
  cargo test --manifest-path fuzz/Cargo.toml --locked --test differential __ephyra_check -- --ignored --nocapture
  log=$(mktemp)
  printf 'Differential log in %s\n' "$log"
  cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --nocapture --test-threads=1 2>&1 | tee "$log"
  python3 fuzz/coverage.py "$log"
fi
