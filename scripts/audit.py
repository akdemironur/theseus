"""Fail the verification command on a new axiom, skipped check or placeholder proof."""

from pathlib import Path
import re
import sys

from axiom_report import check_axioms

output = sys.stdin.read()
print(output, end="")
try:
    count = check_axioms(Path("tests/Audit.lean").read_text(), output, "Theseus")
except ValueError as error:
    sys.exit(str(error))
if not count:
    sys.exit("empty axiom inventory")

for source in Path("Theseus").glob("*.lean"):
    if source.name == "Frontend.lean":
        continue
    if re.search(r"\b(?:sorry|admit|partial|unsafe|axiom)\b", source.read_text()):
        sys.exit(f"check forbidden declaration or proof placeholder in {source}")

# The proof tree is separate from the IO frontend and the legacy checks.
# Lean also traverses all definitions, including private ones, in
# tests/LogicDependencies.lean. Keep this source scan independent of imports.
logic = Path("Theseus/Logic")
trial = Path("Theseus/Trial")
proofs = [Path("Theseus/Logic.lean"), *Path("Theseus/Library").rglob("*.lean"),
          Path("tests/UniqueCalls.lean"), Path("tests/UniqueMethods.lean"), Path("tests/UniqueAssignment.lean"),
          Path("tests/UniqueCleanup.lean"), Path("tests/UniqueDestruction.lean"),
          Path("tests/PointerBatch.lean"), Path("tests/MiniRead.lean"),
          Path("tests/MiniObservers.lean"), Path("tests/MiniCharge.lean"),
          Path("tests/MiniConstruct.lean"),
          Path("tests/MiniCreateUse.lean"),
          Path("tests/MiniNoGrow.lean"),
          Path("tests/MiniReserveUse.lean"),
          Path("tests/MiniDelete.lean"),
          Path("tests/MiniRemoval.lean"),
          Path("tests/MiniClear.lean"),
          Path("tests/MiniRemoveUse.lean"),
          Path("tests/MiniTracked.lean"),
          Path("tests/ScalarCleanup.lean"),
          Path("tests/MiniDestroyUse.lean"),
          Path("tests/MiniGrowthAbort.lean"),
          Path("tests/MiniAppend.lean"),
          Path("tests/MiniAppendUse.lean"),
          Path("tests/MiniTransfers.lean"),
          Path("tests/MiniGrowthUse.lean"),
          Path("tests/MiniAssignment.lean"),
          Path("tests/MiniMoveUse.lean"),
          Path("tests/MiniCopy.lean"),
          Path("tests/MiniGrowFrame.lean"),
          Path("tests/MiniLocals.lean"),
          Path("tests/MiniGrowPrefix.lean"),
          Path("tests/MiniGrowRollback.lean"),
          Path("tests/MiniTrackedMoves.lean"),
          Path("tests/MiniGrowLast.lean"),
          Path("tests/MiniGrowRun.lean"),
          Path("tests/MiniGrowUse.lean"),
          Path("tests/CatchBlock.lean"),
          Path("tests/MiniPreallocate.lean"),
          Path("tests/MiniPushRun.lean"),
          Path("tests/MiniPushUse.lean"),
          Path("tests/MiniRelocateLoop.lean"),
          Path("tests/MiniRelocateUse.lean"),
          Path("tests/MiniReserveRun.lean"),
          Path("tests/CellRun.lean"),
          Path("tests/ConcurrentFIFO.lean"),
          Path("tests/ConcurrentRuns.lean"),
          Path("tests/InventoryWitness.lean"),
          Path("tests/MiniExchange.lean"),
          Path("tests/MiniExchangeUse.lean"),
          Path("tests/MiniFailureIndex.lean"),
          Path("tests/MiniHighWater.lean"),
          Path("tests/MiniHistory.lean"),
          Path("tests/MiniHistoryUse.lean"),
          Path("tests/QueueCertified.lean"),
          Path("tests/QueuePair.lean"),
          Path("tests/RingMixedSources.lean"),
          Path("tests/ThreadMachine.lean"),
          Path("tests/ThreadWP.lean"),
          Path("tests/MiniStorage.lean"), Path("tests/MiniLayout.lean"), Path("tests/MiniPlan.lean"),
          Path("tests/ListLink.lean"), Path("tests/ListDestruction.lean"), Path("tests/PointerTable.lean"),
          Path("tests/UniqueLink.lean"), Path("tests/UniqueConstructor.lean"), Path("tests/ListConstructor.lean"),
          Path("tests/UniqueLayout.lean"), Path("tests/UniqueOwnership.lean"),
          Path("tests/DynamicLink.lean"), Path("tests/DynamicRollback.lean"),
          Path("tests/Dynamic.lean"), Path("tests/DynamicRules.lean"), Path("Theseus/AllocationTrace.lean"),
          Path("tests/Slice.lean"), Path("tests/Subscript.lean"),
          Path("tests/ReverseInvariant.lean"), Path("tests/ReverseSteps.lean"),
          Path("tests/ReverseCall.lean"), Path("tests/ReverseLink.lean"),
          Path("tests/Indexed.lean"), Path("tests/QueueModel.lean"),
          Path("tests/QueueCalls.lean"), Path("tests/QueueMethods.lean"),
          Path("tests/Batch.lean"), Path("tests/QueueHistory.lean"), Path("tests/QueueLink.lean"),
          Path("tests/QueueConstructor.lean"), Path("tests/QueueDestruction.lean"),
          Path("tests/QueueLayout.lean"), Path("tests/Method.lean"), Path("tests/QueueContract.lean"),
          *logic.rglob("*.lean"), *trial.rglob("*.lean"),
          Path("tests/LogicInterface.lean"), Path("tests/LogicClients.lean")]
proofs.extend([Path("Theseus/Framework.lean"), *Path("Theseus/Framework").rglob("*.lean"),
               *Path("Theseus/Applications").rglob("*.lean"), *Path("tests/framework").rglob("*.lean")])
for source in proofs:
    if re.search(r"\b(?:sorry|sorryAx|admit|partial|unsafe|axiom|native_decide|implemented_by)\b"
                 r"|\bofReduce(?:Bool|Nat)\b", source.read_text()):
        sys.exit(f"check forbidden declaration or proof shortcut in {source}")

# Surface restrictions apply to the scripts a user writes, separately from
# the trusted-by-proof rules and the mechanically checked layout modules.
clients = [logic / f"{module}.lean" for module in
           ("Reference", "LoopClient", "CounterClient", "CounterMain", "RestoreClient", "Tutorial")]
clients.extend(sorted(trial.rglob("Client.lean")))
clients.extend(sorted(Path("Theseus/Library").rglob("Client.lean")))
clients.extend(Path(f"Theseus/Library/Queue/Client{letter}.lean") for letter in "AB")
clients.extend(Path("Theseus/Library") / p for p in (
    "Mini/HistoryClient.lean", "Concurrent/CellClient.lean", "Concurrent/FifoClient.lean"))
clients.extend(Path("Theseus/Applications") / name for name in (
    "CellContract.lean", "CellImplementation.lean", "CellCompat.lean", "CellClient.lean", "CellProgram.lean",
    "CellLink.lean", "CellNativeLink.lean", "StrideContract.lean", "StrideImplementation.lean", "StrideRuntime.lean",
    "StrideClient.lean", "StrideLink.lean",
    "Growth/Body.lean",
    "QueueActions.lean", "QueueBuild.lean", "QueueTransitions.lean", "QueueEnd.lean", "QueueAPI.lean",
    "Owner.lean", "OwnerCompat.lean", "OwnerEffects.lean", "OwnerBasic.lean", "OwnerNested.lean", "OwnerMove.lean", "OwnerCreate.lean", "OwnerEnd.lean",
    "Seek/Body.lean", "Seek/Implementation.lean", "Seek/ImplementationAt.lean",
    "Seek/Selected.lean", "Seek/SelectedAt.lean", "Slots/Selected.lean",
    "ChainAPI.lean", "ChainLink.lean",
    "SeekClient/Interface.lean", "SeekClient/Public.lean", "SeekLink.lean",
    "OwnerClientA.lean", "OwnerClientB.lean", "OwnerClientC.lean", "OwnerClientLink.lean",
    "OwnerClientCompat.lean", "OwnerRegistration.lean",
    "Remit.lean", "Credit.lean", "RemitLink.lean", "RemitExact.lean",
    "CircularOriginalWindow.lean", "CircularOriginalWeighted.lean", "CircularOriginalLink.lean",
    "CircularWindow.lean", "CircularWeighted.lean", "CircularLink.lean", "CircularResults.lean",
    "ChainLifetime.lean",
    "QueuePublic.lean", "QueueCallerA.lean", "QueueCallerB.lean", "QueueCallerLink.lean",
    "ChainCallerRegister.lean", "ChainCallerGeneric.lean", "ChainCallerOpen.lean",
    "ChainCallerSample.lean", "ChainCallerCompat.lean", "ChainCallerNative.lean",
    "ChainCallerExact.lean",
    "ReverseOriginalLink.lean", "QueueOriginalA.lean", "QueueOriginalB.lean",
    "QueueOriginalLink.lean", "SeekOriginalLink.lean", "ChainOriginalLink.lean",
    "RestoreOpen.lean", "RestoreTrace.lean", "RecoverOpen.lean", "RecoverTrace.lean",
    "RestoreNative.lean", "RestoreResults.lean",
    "OwnerInput.lean", "OwnerLaunchA.lean", "OwnerLaunchB.lean", "OwnerLaunch.lean",
    "Series/Interface.lean", "Series/Public.lean", "SeriesLink.lean",
    "ReusingOpen.lean", "ReusingLink.lean",
    "AdvanceCode.lean", "AdjustCode.lean", "ConversionLink.lean",
    "AbortChild.lean", "AbortBody.lean", "StopProof.lean",
    "Mixed/ClassModels.lean", "Mixed/ClassClients.lean", "Mixed/ClassProviders.lean", "Mixed/ClassLink.lean",
    "Mixed/Register.lean", "Mixed/Clients.lean", "Mixed/Link.lean",
    "ChainPublic.lean",
    "RestoreActivated.lean", "RestoreActivatedLink.lean",
    "ReverseCaller.lean", "ReversePublic.lean",
    "Reverse.lean", "ReverseNative.lean", "ReverseCompat.lean",
    "Award.lean", "Penalty.lean", "Increment.lean", "IncrementAdapter.lean", "Prefix.lean",
    "ReferenceClient.lean", "ReferenceClientAdapter.lean", "AwardClient.lean", "PenaltyClient.lean",
    "SignedWrite.lean", "DialWrite.lean", "ReferenceDirect.lean", "SignedDirect.lean", "DialDirect.lean",
    "DialClient.lean", "SignedClient.lean", "Dial.lean", "Signed.lean"))
machine = re.compile(
    r"\b(?:Memory|Block|Instr|State|Step|Steps|Stack|Code|Segment|To|CoreLife|"
    r"outgoing|mem_outgoing|run|explore|traverse|fuel|fixed|initial_sound|"
    r"bindRef|putInt|HasInt|Expr|Stmt|Func|Scope|mkAddr|guard_next|guard_block)\b"
    r'|"(?:d\d+|0x[\da-fA-F]+|[^"]*:\d+:\d+)"|\.blocks?\b|#\[|⟨\s*\d+\s*,\s*\d+\s*⟩')
for source in clients:
    match = machine.search(source.read_text())
    if match:
        sys.exit(f"machine detail {match[0]!r} in public proof script {source}")
    if source.is_relative_to(trial):
        mod = ".".join(source.parent.parts)
        contents = source.read_text()
        imports = re.findall(r"^[ \t]*(?:public\s+)?import\s+(.+)$", contents, re.M)
        if not (0 < contents.find("theorem caller ") < contents.find("theorem implementation ")):
            sys.exit(f"abstract caller must elaborate before the body proof in {source}")
        if imports != ["Theseus.Logic", f"{mod}.Program"]:
            sys.exit(f"independent client imports changed in {source}")
print(f"Audited {count} declarations and {len(clients)} C++ proof scripts")
