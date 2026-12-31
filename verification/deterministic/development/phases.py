#!/usr/bin/env python3
"""Select one public development job. No acceptance, held-out or timing verdict."""
import argparse
from contextlib import contextmanager
import json
from pathlib import Path
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import driver
import open_stack as stack
import catalog as c
import framework_replay
from matrix import check as matrix
from pair import generate
from predecessor import require, same

AGREEMENT = """Theseus.Framework.JointLoop Theseus.Framework.JointAgreement Theseus.Framework.SeparateLoop
    Theseus.Framework.Physical Theseus.Framework.PhysicalWalk tests.framework.JointLoop tests.framework.JointDrain
    tests.framework.partial.Library tests.framework.partial.Local tests.framework.partial.Model
    tests.framework.partial.Check tests.framework.partial.Witness tests.framework.partial.Controls
    tests.framework.partial.Separate tests.framework.PhysicalSearch tests.framework.PhysicalDrain
    tests.framework.PhysicalPartial tests.framework.PhysicalCalls tests.framework.PhysicalPrefix
    tests.framework.PhysicalControls"""
LOOP_INPUTS = """tests.framework.partial.Separate tests.framework.partial.Witness tests.framework.partial.Library
    tests.framework.JointLoop tests.framework.JointDrain Theseus.Framework.SeparateLoop Theseus.Framework.JointLoop"""
ACTIVE_INPUTS = ("Theseus.Framework.LifetimeComposition CompositionMode ActiveCut ActiveCutResume ActiveCutEnd "
                 "ActiveCutControls tests.framework.KernelDeps")
# Each additional proof family has a separate audit root and import boundary.
# The directories are relative to tests/framework. Keep the fixed panel unchanged.
FAMILIES = {
    "queue-endpoint": (2, "adapter refine", "views/endpoint", "EndpointPaths", {
        "Endpoint": "Theseus.Library.Queue.History",
        "EndpointCase": "Endpoint Theseus.Library.Queue.ClientBranches Theseus.Logic.Subscript",
        "EndpointExit": "EndpointCase Theseus.Library.Reverse.ClientCleanup",
        "EndpointLinked": "Endpoint RefineQueue",
        "EndpointAudit": "EndpointLinked EndpointExit tests.framework.KernelDeps",
        "EndpointResult": "EndpointExit",
        "EndpointWitness": "EndpointResult EndpointLinked Theseus.Run",
        "EndpointPaths": "EndpointAudit EndpointWitness",
    }, "RefineQueue"),
    "residual-queue": (6, "specialize", "residual", "ResidualQueueChecks", {
        "ResidualPrograms": "Theseus.Framework.ResidualMode EraseInput Theseus.Library.Queue.Library",
        "ResidualOperations": "ResidualPrograms Theseus.Framework.Normalize",
        "ResidualDispatch": "ResidualOperations Theseus.Framework.ResidualLink Theseus.Library.Queue.Calls",
        "ResidualCalls": "ResidualDispatch",
        "ResidualQueueLink": "ResidualCalls Theseus.Framework.MethodRefinement Theseus.Library.Queue.Implementation "
                             "Theseus.Library.Queue.ClientA Theseus.Library.Queue.ClientB Theseus.Library.Queue.Links",
        "ResidualQueueChecks": "ResidualQueueLink tests.framework.AuditParts",
    }, "EraseInput Theseus.Framework.Residual Theseus.Framework.ResidualMode Theseus.Framework.ResidualLink"),
    "checksum-edges": (7, "pure certificate", "synthesis/edges", "ChecksumEdgeAudit", {
        "ProofEdge": "Lean",
        "ChecksumBridge": "ProofEdge TemplateChecksum",
        "ChecksumReplay": "ChecksumBridge tests.framework.pure.ChecksumCertificate",
        "ChecksumDispatch": "ChecksumBridge tests.framework.pure.DispatchChecksum",
        "ChecksumDirect": "ChecksumBridge",
        "ChecksumEdgeControls": "ChecksumBridge",
        "ChecksumEdgeAudit": "ChecksumReplay ChecksumDispatch ChecksumDirect ChecksumEdgeControls "
                             "tests.framework.AuditModules",
    }, "TemplateChecksum RecurrenceSource RecurrenceCall tests.framework.pure.ChecksumCertificate "
       "tests.framework.pure.DispatchChecksum"),
    "commit-ledger": (10, "counters prefix protected", "protocol", "ProtocolCommitAudit", {
        "ProtocolCommits": "Theseus.Framework.ProtocolTotals",
        "ProtocolCommitLink": "ProtocolCommits ProtocolRealize",
        "ProtocolCommitCases": "ProtocolCommitLink ProtocolCases",
        "ProtocolCommitRecords": "ProtocolCommitLink ProtocolCases",
        "ProtocolLive": "ProtocolCommits",
        "ProtocolLiveCuts": "ProtocolLive ProtocolCommitCases",
        "ProtocolCommitAudit": "ProtocolCommitRecords ProtocolLiveCuts tests.framework.AuditModules",
    }, "ProtocolRealize ProtocolCases ProtocolCompressed Theseus.Framework.ProtocolTotals"),
}

BASE_MODULES = "ScalarBind RangeCall RangeMode ScalarOrders ScalarRead ScalarCall".split()
SCALAR_MODULES = BASE_MODULES + (
    "LoopSyntax ScalarFlow ScalarLaws ScalarSearch ScalarSuffix ScalarRunLength "
    "ScalarExtrema ScalarSubarray ScalarExcursion ScalarWindow ScalarDistance ScalarFor ScalarStops ScalarWindowSearch ScalarInfer"
).split()
MUTABLE_MODULES = BASE_MODULES + "ScalarLaws MutableCall LoopSyntax MutableFlow MutableLaws MutableVC MutableInfer".split()


def framework_inputs(modules):
    return " ".join("Theseus.Framework." + m for m in modules)


# (phase, affected matrix rows, root, mandatory applications and controls).
# These are source/command selections, never assertions that a row passed.
JOBS = {
    "occurrence": (1, "diagnose", "tests.framework.Occurrence", "Theseus.Framework.Occurrence"),
    "inspect": (1, "diagnose", "tests.framework.Inspect", "Theseus.Framework.Inspect"),
    "moved": (1, "diagnose", "MovedAudit", "MovedRead MovedReplay Moved tests.framework.diagnostics.Site "
              "tests.framework.diagnostics.Probe Theseus.Framework.Inspect Theseus.Framework.SpatialPlan"),
    "resources": (1, "extract wand", "tests.framework.ResourceLaws", "Theseus.Framework.ResourceLaws"),
    "spatial": (1, "extract match", "tests.framework.SpatialPlan", "Theseus.Framework.SpatialPlan"),
    "views": (2, "views adapter refine", "ViewsAudit", "Queue Prefix Chain Unique RefineQueue RefineUnique"),
    "direct-adapters": (2, "adapter", "DirectAudit", "DirectControls DirectQueue DirectUnique "
                        "DirectQueueLink DirectUniqueLink QueueDescription Unique tests.framework.AuditModules"),
    "mixed": (2, "mixed", "MixedAudit", "MixedList MixedLink MixedWitness"),
    "matching": (2, "matcher-adapter", "MatchAudit",
                 "MatchQueue MatchUnique RefineQueue RefineUnique tests.framework.invoke.Check "
                 "tests.framework.AuditParts Theseus.Framework.SpatialPlan Theseus.Framework.Refinement"),
    "physical": (3, "physical", "tests.framework.PhysicalAudit",
                 "tests.framework.PhysicalControls tests.framework.PhysicalCalls tests.framework.PhysicalPrefix"),
    "scan": (3, "joint", "tests.framework.JointLoop", "Theseus.Framework.JointLoop"),
    "drain": (3, "joint", "tests.framework.JointDrain", "Theseus.Framework.JointLoop"),
    "joint": (3, "joint", "tests.framework.partial.Controls",
              "tests.framework.JointDrain tests.framework.partial.Witness"),
    "separate": (3, "joint", "tests.framework.partial.Separate",
                 "tests.framework.JointLoop tests.framework.JointDrain Theseus.Framework.SeparateLoop"),
    "agreement": (3, "joint physical", "tests.framework.partial.JointAudit",
                  AGREEMENT + " tests.framework.KernelDeps tests.framework.AuditModules tests.framework.AuditParts"),
    "manual": (3, "physical joint", "tests.framework.partial.Manual", LOOP_INPUTS),
    "explicit": (3, "physical joint", "tests.framework.partial.Explicit", LOOP_INPUTS),
    "interleaved": (3, "joint physical", "JointComparison",
                    "OpenClear Interleaved PaidClear InterleavedAudit Destructor DestructorAudit DualClear "
                    "JointResults tests.framework.JointDrain Theseus.Framework.JointLoop"),
    "potential": (3, "potential", "PotentialAudit", "PotentialBounds Potential"),
    "composition": (4, "composition-law active", "CompositionAudit", "CompositionControls CompositionWitness"),
    "active-cut": (4, "composition-law active", "ActiveCutAudit", ACTIVE_INPUTS),
    "active-frame": (4, "composition-law active", "ActiveFrameAudit",
                     ACTIVE_INPUTS + " ActiveFrame ActiveFrameMain ActiveFrameRead tests.framework.AuditModules"),
    "boundaries": (4, "cleanup recovery", "BoundaryDeps", "BoundaryControls BoundaryRecovery BoundaryLink"),
    "growth": (4, "active recovery loop-cleanup", "GrowthClosure", "GrowthDeps GrowthCases GrowthWitness"),
    "growth-traversal": (4, "loop-cleanup", "InteractionLoopAudit",
                         "InteractionLoop InteractionLoopCharges Theseus.Framework.SeparateLoop"),
    "growth-combinations": (4, "loop-cleanup", "InteractionAudit",
                            "InteractionClient InteractionLink InteractionLoop InteractionCleanup "
                            "InteractionCleanupFill InteractionCleanupRun GrowthProvider GrowthClient"),
    "partial-combinations": (4, "loop-cleanup", "tests.framework.partial.InteractionAudit",
                             "tests.framework.partial.Interaction tests.framework.partial.InteractionCleanup "
                             "tests.framework.partial.Manual Theseus.Framework.LifetimeGrowth " + LOOP_INPUTS),
    "recurrence": (5, "recurrence", "RecurrenceAudit", "RecurrenceControls RecurrenceSeriesCall RecurrenceCall"),
    "invariant": (5, "infer candidate", "InvariantAudit", "InvariantControls"),
    "scalar-infer": (5, "infer candidate", "AuditInference", "Program Automatic Variants OtherLoops "
                     "Distinct ThreePaths tests.framework.PackageScope " + framework_inputs(SCALAR_MODULES)),
    "mutable-vc": (5, "infer", "AuditMutable", "FlagProgram TransferProgram FrameProgram "
                   "Flag Reverse Partition Remove Fill Frame tests.framework.PackageScope "
                   + framework_inputs(MUTABLE_MODULES)),
    "auxiliary": (5, "lemma", "AuxiliaryAudit", "AuxiliaryControls"),
    "auxiliary-binary": (5, "lemma", "AuxiliaryTreeCellsAudit",
                         "Theseus.Framework.AuxiliaryBinary AuxiliaryTree AuxiliaryTreeRun "
                         "AuxiliaryTreeControls AuxiliaryTreeAudit AuxiliaryTreeCheck "
                         "TreeBody TreeCaller TreeLink tests.framework.AuditParts"),
    "chain-compare": (5, "lemma", "ChainCompareAudit",
                      "ChainCompareLaw ChainCompareCaller ChainCompareLibrary ChainCompareManual "
                      "ChainCompareSearch ChainCompareRun ChainCompareControls tests.framework.AuditParts"),
    "physical-scan": (5, "infer", "PhysicalMixedAudit",
                      "PhysicalScan PhysicalProgress PhysicalInvoke PhysicalReject RemoveMode RemoveFacts "
                      "TemplateFacts tests.framework.PhysicalSearch tests.framework.PhysicalCalls"),
    "owned-progress": (5, "infer", "OwnedProgressAudit", "OwnedProgress OwnedProgressWalk "
                       "OwnedProgressInvoke OwnedProgressCases tests.framework.PhysicalPrefix "
                       "tests.framework.PhysicalCalls tests.framework.PhysicalPartial"),
    "templates": (5, "infer candidate", "TemplateAudit", "TemplateFacts TemplateStride TemplateSeries "
                  "TemplateErase TemplateScan TemplateReverse TemplateChecksum PropagationControls"),
    "remove-inference": (5, "infer candidate", "RemoveAudit", "RemoveFacts RemoveMode RemoveSites RemoveControls"),
    "erase-helper": (5, "lemma", "EraseHelperAudit", "EraseHelperLaw EraseHelperRun EraseHelperControls Program"),
    "propagation": (5, "infer candidate", "PropagationAudit", "PropagationControls"),
    "extraction": (6, "plan structural", "tests.framework.plan.ExtractionAudit",
                   "tests.framework.plan.ExtractionControls tests.framework.plan.ExtractionReplay"),
    "normalize": (6, "normalize", "tests.framework.plan.NormalizeClosure",
                  "tests.framework.plan.NormalizeControls tests.framework.plan.NormalizeAudit"),
    "normalize-budget": (6, "normalize", "tests.framework.total.NormalizeBudget", "Theseus.Framework.Normalize"),
    "pure": (7, "pure saturate certificate", "tests.framework.pure.Closures",
             "tests.framework.pure.Controls tests.framework.pure.SaturateControls"),
    "dispatch": (7, "pure", "tests.framework.pure.DispatchAudit",
                 "tests.framework.pure.DispatchControls tests.framework.pure.DispatchChecksum"),
    "checksum-linear": (7, "pure certificate", "tests.framework.pure.ChecksumAudit",
                        "RecurrenceSource RecurrenceCases tests.framework.pure.ChecksumCertificate "
                        "tests.framework.pure.ChecksumControls tests.framework.pure.DispatchChecksum "
                        "Theseus.Framework.Pure Theseus.Framework.Recurrence"),
    "linked-room": (7, "pure", "tests.framework.pure.LinkedAudit",
                    "tests.framework.pure.LinkedRoom tests.framework.pure.LinkedReverse "
                    "tests.framework.pure.LinkedClient tests.framework.pure.LinkedControls "
                    "Theseus.Framework.Pure Theseus.Framework.PureHints tests.framework.AuditModules"),
    "seek": (8, "algorithm", "SeekAudit", "SeekControls SeekInstances SeekIndices"),
    "clients": (8, "algorithm", "SeekClientCompare",
                "SeekClientLink SeekClientAudit SeekInstances SeekRuns SeekSchema Theseus.Framework.Algorithm"),
    "count": (8, "algorithm", "CountReachAudit", "CountAudit CountReached CountSeries CountStack "
              "CountAtSite CountValidation CountPaths CountControls CountPositions CountCallAudit "
              "CountCallSelection CountRuns CountExpressions CountSelection A"),
    "protocol": (10, "counters prefix protected", "ProtocolClosure",
                 "ProtocolControls ProtocolWitness ProtocolCompare ProtocolDeps"),
    "equal": (10, "prefix", "ProtocolEqualAudit", "Theseus.Framework.ProtocolReturns ProtocolEqual "
              "ProtocolEqualLink ProtocolPaths ProtocolWitness tests.framework.AuditParts"),
    "bookkeeping": (10, "counters prefix protected", "ProtocolCompressedAudit",
                    "Theseus.Framework.ProtocolSchedule ProtocolCompressed ProtocolPrefixCompare "
                    "ProtocolPrefixAudit ProtocolProtectedCompare ProtocolProtectedAudit "
                    "ProtocolCompare ProtocolControls ProtocolWitness ProtocolEqualLink"),
    "release-frame": (10, "counters prefix protected", "ProtocolRealizeAudit",
                      "ProtocolFrame ProtocolFrameLink ProtocolFrameAudit ProtocolLink Theseus.Framework.ProtocolSafety "
                      "ProtocolQuota ProtocolShuffle ProtocolDelivery ProtocolEnumeration ProtocolCompressed "
                      "ProtocolFinish ProtocolRealize ProtocolCases Theseus.Framework.ProtocolSchedule"),
    "spec-ownership": (11, "specification", "OwnedAudit", "OwnedCover OwnedProgram OwnedTotal OwnedCorrect "
                       "OwnedCall OwnedRelease OwnedLink UniqueContract UniqueWitness tests.framework.KernelDeps"),
    "invoke-depth": (11, "public", "tests.framework.total.InvokeDepth", "Theseus.Framework.InvokeStore"),
    "tree": (11, "public", "TreeAudit", "TreeDiagnostic TreeWitness TreeLink"),
    "finite": (12, "automatic", "StackAudit", "StackClient StackProvider StackControls StackWitness"),
    "finite-outcome": (12, "automatic", "StackOutcomeAudit", "StackClient StackProvider StackLink StackWitness "
                       "StackOutcome StackOutcomeControls Theseus.Framework.FiniteOutcome"),
    **{name: (phase, rows, root, " ".join([*(m for m in imports if m != root), extra]))
       for name, (phase, rows, _, root, imports, extra) in FAMILIES.items()},
    "finite-open": (12, "automatic", stack.ROOT, " ".join(stack.GROUP) +
                    " tests.framework.PackageScope Theseus.Framework.FiniteOutcome Theseus.Framework.PublicEntry"),
}

# Explicitly bound module paths. Avoid probing .lake to decide which modules
# to compile. A job with a new unregistered local import must fail planning.
FLAT = {
    **c.PHASE_ONLY,
    "joint": """OpenClear Interleaved PaidClear InterleavedAudit Destructor DestructorAudit DualClear
        JointResults JointComparison""",
    "finite-open": " ".join(stack.FLAT),
    "finite-hidden": " ".join(stack.HIDDEN),
    "finite-rows": " ".join(stack.INSPECTIONS),
    "finite-automatic": "StackOutcome StackOutcomeControls StackOutcomeAudit",
    "specification": "UniqueContract UniqueWitness",
    "specification/owned": "OwnedCover OwnedProgram OwnedTotal OwnedCorrect OwnedCall OwnedRelease OwnedLink OwnedAudit",
    "inspection": "MovedRead MovedReplay MovedAudit",
    "": "Potential PotentialBounds PotentialAudit",
    "lifetime": """CompositionMode CompositionExamples CompositionActive CompositionRuns CompositionWitness
        ActiveCut ActiveCutResume ActiveCutEnd ActiveCutControls ActiveCutAudit
        ActiveFrame ActiveFrameMain ActiveFrameRead ActiveFrameAudit
        CompositionControls CompositionAudit BoundaryMode BoundaryApplications BoundaryRecovery BoundaryLink
        BoundaryControls BoundaryDeps GrowthOperation GrowthPrefix GrowthActive GrowthRollback GrowthProvider
        GrowthClient GrowthLink GrowthWitness GrowthCases GrowthDeps GrowthClosure
        InteractionLoop InteractionLoopCharges InteractionLoopAudit InteractionCleanup InteractionCleanupFill
        InteractionCleanupRun InteractionClient InteractionLink InteractionAudit""",
    "algorithms": """SeekSchema SeekRuns SeekInstances SeekIndices SeekControls SeekAudit
        SeekClientLink SeekClientAudit SeekClientCompare
        CountSelection CountResolve CountRuns CountExpressions CountControls CountPositions CountCallSelection
        CountCallAudit CountAudit CountPaths CountStack CountValidation CountAtSite CountSeries
        CountReached CountReachAudit""",
    "protocol": """ProtocolOpen ProtocolLink ProtocolExamples ProtocolControls ProtocolWitness ProtocolPaths
        ProtocolCompare ProtocolDeps ProtocolMeasure ProtocolClosure ProtocolEqual ProtocolEqualLink ProtocolEqualAudit
        ProtocolPrefixCompare ProtocolPrefixAudit ProtocolProtectedCompare ProtocolProtectedAudit
        ProtocolCompressed ProtocolCompressedAudit ProtocolFrame ProtocolFrameLink ProtocolFrameAudit
        ProtocolQuota ProtocolShuffle ProtocolDelivery ProtocolEnumeration
        ProtocolFinish ProtocolRealize ProtocolCases ProtocolRealizeAudit""",
}
DOTTED = """Inspect SpatialPlan ResourceLaws Occurrence JointLoop JointDrain total.NormalizeBudget total.InvokeDepth
    partial.Library partial.Local partial.Model partial.Check partial.Witness partial.Controls partial.Separate
    partial.JointAudit partial.Manual partial.Explicit partial.InteractionCleanup partial.Interaction
    partial.InteractionAudit
    PhysicalSearch PhysicalDrain PhysicalPartial PhysicalControls PhysicalCalls PhysicalPrefix PhysicalAudit
    plan.ExtractionSites plan.ExtractionReplay plan.ExtractionCalls plan.ExtractionControls plan.ExtractionScale
    plan.ExtractionProposals plan.ExtractionAudit plan.NormalizeBorrow plan.NormalizeScan plan.NormalizeControls
    plan.NormalizeAudit plan.NormalizeClosure pure.Audit pure.Certified pure.Closures pure.Controls pure.Native
    pure.Proposals pure.Replay pure.Sites pure.SaturateAudit pure.SaturateControls pure.SaturateDirected
    pure.SaturateProposals pure.SaturateReplay pure.SaturateSites pure.DispatchSites pure.DispatchIntegral
    pure.DispatchChecksum pure.DispatchControls pure.DispatchAudit
    pure.ChecksumCertificate pure.ChecksumControls pure.ChecksumAudit
    pure.LinkedRoom pure.LinkedReverse pure.LinkedClient pure.LinkedControls pure.LinkedAudit"""
ENGINES = """AuxiliaryBinary Inspect SpatialPlan ResourceLaws Physical PhysicalWalk SeparateLoop JointAgreement Potential LifetimeComposition
    LifetimeBoundary LifetimeGrowth Separation SeparationPlan SeparationHints Normalize NormalizeMeasure Pure
    PureHints Saturate SaturateGraph Dispatch DispatchMode Algorithm AlgorithmCount AlgorithmRange
    AlgorithmOperators AlgorithmFrame AlgorithmBranch AlgorithmTraversal AlgorithmInvocation AlgorithmTemplate
    ProtocolCounters ProtocolReplay ProtocolIdentity ProtocolCharge ProtocolLoan ProtocolStep ProtocolSafety
    ProtocolTotals ProtocolReturns ProtocolSchedule"""
PARTIAL = "tests/framework/partial/list.hpp"
LIBRARY = "tests/framework/partial/Library.lean"
D = "verification/deterministic/"
T = "tests/framework/"


def closure(graph, root):
    seen, pending = set(), [root]
    while pending:
        current = pending.pop()
        if current in seen:
            continue
        seen.add(current)
        if current in graph:
            pending.extend(graph[current]["imports"])
    return seen


def binary_roles(case):
    """Only the final audit compares the two clients and legacy links."""
    graph = case["graph"]
    engine = "Theseus.Framework.AuxiliaryBinary"
    base, run, cells = "AuxiliaryTree", "AuxiliaryTreeRun", "AuxiliaryTreeCheck"
    ctrl, audit = "AuxiliaryTreeControls", "AuxiliaryTreeAudit"
    same(case["root"], "AuxiliaryTreeCellsAudit", "binary audit root")
    same(case["native"], {
        "TreeLibrary": dict(definition="Theseus.Tests.TreeInput.library",
                            files=[T + "tree/tree.hpp"], flags=["--library", "--declarations"]),
        "TreeProgram": dict(definition="Theseus.Tests.TreeInput.program",
                            files=[T + "tree/tree.cpp", T + "tree/tree.hpp"],
                            flags=["--link", T + "tree/tree.hpp", "--declarations"]),
    }, "binary tree inputs")
    same(graph[engine]["imports"], ["Theseus.Framework.AuxiliaryMode"], "binary search base")
    require(not any(m.startswith(("Tree", "Theseus.Framework.Tree", base, "tests."))
                    for m in closure(graph, engine)), "binary search uses application")
    same(graph[base]["imports"], [engine, "Theseus.Framework.TreeMeasure"], "binary helper imports")
    same(graph[ctrl]["imports"], [base], "binary controls")
    only_cells = {cells, "AuxiliaryTreeSweep", "AuxiliaryTreeStep",
                  "AuxiliaryTreeRead", "AuxiliaryTreeCells"}
    clients = only_cells | {run, ctrl, audit, "TreeLink", "TreeDiagnostic", "TreeWitness"}
    for arm, required in ((run, {run}), (cells, only_cells)):
        used = closure(graph, arm)
        same(sorted(used & clients), sorted(required), "binary arm isolation")
        require({base, engine, "TreeBody", "TreeCaller", "TreeLibrary", "TreeProgram"} <= used,
                "binary client lost body or caller")
    for root in ("TreeBody", "TreeCaller", "TreeLink"):
        require(base not in closure(graph, root), "binary law leaked to original")


def checksum_roles(case):
    """Keep the three execution proofs independent up to the comparison."""
    pure = "tests.framework.pure."
    cert, ctrl, main, dispatch = [pure + n for n in
        ("ChecksumCertificate", "ChecksumControls", "ChecksumAudit", "DispatchChecksum")]
    recurrence = "RecurrenceCases"
    source = "RecurrenceSource"
    graph = case["graph"]
    same(case["root"], main, "checksum root")
    same(case["native"], {source: dict(definition="Theseus.Tests.RecurrenceSource.program",
        files=[T + "synthesis/Recurrence.hpp", "examples/library/int_list.hpp"],
        flags=["--library", "--include", "examples/library", "--declarations"])}, "checksum input")
    roles = {cert, recurrence, dispatch}
    for arm in (cert, recurrence, dispatch):
        used = closure(graph, arm)
        require(roles & used == {arm}, "checksum arm isolation")
        require(source in used and ctrl not in used, "checksum source and controls")
    same(graph[cert]["imports"], [source, "Theseus.Framework.Pure",
         "Theseus.Framework.Recurrence", "Theseus.Framework.SelectionMode"], "checksum certificate")
    same(graph[ctrl]["imports"], [cert], "checksum controls")
    same(graph[main]["imports"], ["tests.framework.AuditModules", ctrl, dispatch, recurrence],
         "checksum audit")


def client_roles(case):
    """Check the source import cut. The Lean audit separately checks proof dependencies."""
    graph = case["graph"]
    order = case["order"]
    link, audit, comparison = "SeekClientLink", "SeekClientAudit", "SeekClientCompare"
    require(order.index(link) < order.index(audit) < order.index(comparison), "client order")
    witness, original = "Theseus.Applications.SeekWitness", "Theseus.Applications.SeekResults"
    same(graph[audit]["imports"], [link, witness, "tests.framework.AuditModules"], "client audit imports")
    same(graph[comparison]["imports"], [audit, original], "client comparison imports")
    require("Theseus.Applications.SeekClient.Public" in closure(graph, link) and witness not in closure(graph, link),
            "client link boundary")
    previous = {original, "Theseus.Applications.SeekLink", "Theseus.Applications.SeekOriginalLink",
                "Theseus.Applications.Seek.Implementation", "Theseus.Applications.Seek.ImplementationAt",
                "Theseus.Library.Search.Implementation", "Theseus.Library.Search.Link", "Theseus.Library.Search.Results"}
    require(previous.isdisjoint(closure(graph, audit)), "premature client result")


def bookkeeping_roles(case):
    graph, order = case["graph"], case["order"]
    same(graph["ProtocolCompressed"]["imports"],
         ["ProtocolPrefixCompare", "Theseus.Framework.ProtocolSchedule", "Theseus.Framework.ProtocolTotals"],
         "worker projection imports")
    same(graph["ProtocolPrefixCompare"]["imports"],
         ["Theseus.Framework.ProtocolIdentity", "Theseus.Library.Concurrent.Adequacy",
          "Theseus.Library.Concurrent.CellEntry", "Theseus.Library.Concurrent.FifoSource"],
         "public trace imports")
    same(graph["ProtocolCompressedAudit"]["imports"],
         ["ProtocolCompressed", "ProtocolPrefixAudit", "ProtocolProtectedAudit"], "bookkeeping audit imports")
    require(order.index("ProtocolCompressed") < order.index("ProtocolWitness"),
            "witness exposed before public trace proof")
    reached = closure(graph, "ProtocolCompressed")
    require(reached.isdisjoint({"ProtocolLink", "ProtocolWitness", "ProtocolProtectedCompare",
                                "Theseus.Applications.CellSafety", "Theseus.Applications.QueueParallel",
                                "Theseus.Library.Concurrent.FifoWitness", "Theseus.Applications.CellWitness"}),
            "implementation in public trace proof")


def isolated_roles(case, imports):
    """Match the complete local cut, including indirect edges through project imports."""
    graph = case["graph"]
    local = {m for m in graph if not m.startswith("Theseus.")}
    require(local == set(imports), "isolated proof roles")
    same([m for m in case["order"] if m in local], list(imports), "isolated proof order")
    shape = {m: {"imports": deps} for m, deps in imports.items()}
    for mod, deps in imports.items():
        same(graph[mod]["imports"], deps, mod + " inputs")
        require(closure(graph, mod) & local == closure(shape, mod) & local, mod + " local boundary")
    reached = closure(graph, case["root"])
    require(not any("Witness" in m for m in reached), "unexpected witness in isolated proof")
    require({m for m in reached if m.split(".")[0] not in c.EXTERNAL} == set(graph), "isolated graph closure")


def active_roles(case):
    body = "Theseus.Library.Recovery.Body"
    imports = {
        "CompositionMode": ["Theseus.Framework.LifetimeComposition", "Theseus.Framework.BoundaryMode"],
        "ActiveCut": ["CompositionMode", body],
        "ActiveCutResume": ["ActiveCut"],
        "ActiveCutEnd": ["ActiveCutResume"],
        "ActiveCutControls": ["ActiveCutEnd"],
    }
    frame = case["root"] == "ActiveFrameAudit"
    if frame:
        imports.update(ActiveFrame=["ActiveCutControls", "Theseus.Logic.Start"],
                       ActiveFrameMain=["ActiveFrame"], ActiveFrameRead=["ActiveFrameMain"])
    imports["tests.framework.KernelDeps"] = ["Lean"]
    if frame:
        imports["tests.framework.AuditModules"] = ["tests.framework.KernelDeps"]
        imports["ActiveFrameAudit"] = ["ActiveFrameRead", "tests.framework.AuditModules"]
    else:
        imports["ActiveCutAudit"] = ["ActiveCutControls", "tests.framework.KernelDeps"]
    isolated_roles(case, imports)
    graph = case["graph"]
    same(graph[body]["imports"], ["Theseus.Syntax"], "failure translation")
    require(body not in closure(graph, "CompositionMode"), "failure in generic composition")
    require({m for m in graph if m.startswith(("Theseus.Library.", "Theseus.Applications."))} == {body},
            "active source scope")


def linked_roles(case):
    graph, base = case["graph"], "tests.framework.pure.Linked"
    pure, hints = "Theseus.Framework.Pure", "Theseus.Framework.PureHints"
    api, link = "Theseus.Applications.ChainAPI", "Theseus.Library.IntList.Link"
    isolated_roles(case, {
        "tests.framework.KernelDeps": ["Lean"],
        "tests.framework.AuditModules": ["tests.framework.KernelDeps"],
        base + "Room": [pure],
        base + "Reverse": [base + "Room", "Theseus.Library.IntList.ReverseStep"],
        base + "Client": [base + "Reverse", api, link],
        base + "Controls": [base + "Room"],
        base + "Audit": ["tests.framework.AuditModules", base + "Client", base + "Controls", hints],
    })
    require(not any(m.startswith(("Theseus.Library.", "Theseus.Applications."))
                    for m in closure(graph, base + "Controls")), "library in arithmetic controls")
    for role in ("Client", "Controls"):
        require(hints not in closure(graph, base + role), "producer before linked audit")
    ll = "Theseus.Library.IntList."
    client, program = ll + "Client", ll + "Program"
    closed = {link, client, program, ll + "Links", ll + "Implementation", ll + "Methods", ll + "Reverse"}
    proof = closure(graph, base + "Reverse")
    require(proof.isdisjoint(closed) and not any(m.startswith("Theseus.Applications.") for m in proof),
            "completed provider or client in reversal")
    require(closure(graph, api).isdisjoint(closed), "library client or implementation in chain provider")
    opened = closure(graph, client)
    require(not any(m.startswith("Theseus.Applications.") or
                    m.startswith(ll) and not m.startswith(client) and m[len(ll):] not in
                    {"Action", "Automatic", "Contract", "Model", "Public"} for m in opened),
            "provider in open list client")
    require({program, client, ll + "Library", ll + "Implementation"} <= closure(graph, link),
            "incomplete list link")


SCALAR = T + "scalar-auto/"
MUTABLE = T + "mutable/"
# Translation → qualified definition, source and proofs in audit import order.
SCALAR_INPUTS = {
    "Program": ("Demo.program", T + "scalar/search.cpp", {"Automatic": "Demo.Auto.Count Demo.Auto.Lower"}),
    "Variants": ("Demo.Variants.program", SCALAR + "variants.cpp",
                 {"OtherLoops": "Demo.Auto.Below Demo.Auto.After Demo.Auto.Length"}),
    "Distinct": ("Demo.Distinct.program", SCALAR + "distinct.cpp", {"ThreePaths": "Demo.Auto.Different"}),
}
MUTABLE_INPUTS = {
    "FlagProgram": ("Demo.Flag.program", MUTABLE + "flag.cpp", {"Flag": "Demo.Flag"}),
    "TransferProgram": ("Demo.Transfer.program", MUTABLE + "transfer.cpp",
                        {m: "Demo.Transfer." + m for m in ("Reverse", "Partition", "Remove", "Fill")}),
    "FrameProgram": ("Demo.Frame.program", MUTABLE + "frame.cpp", {"Frame": "Demo.Frame"}),
}
# Source manifest order. The import traversal below checks build order independently.
INFERENCE = {
    "scalar-infer": (SCALAR, SCALAR_INPUTS, SCALAR_MODULES),
    "mutable-vc": (MUTABLE, MUTABLE_INPUTS, MUTABLE_MODULES),
}


def register_inference(name):
    """Isolate syntax-only imports without changing the panel's erase translation."""
    folder, inputs, modules = INFERENCE[name]
    apps = [m for _, _, proofs in inputs.values() for m in proofs]
    c.FLAT = dict.fromkeys([JOBS[name][2], *apps], folder.rstrip("/"))
    c.NATIVE = {n: (d, [src], []) for n, (d, src, _) in inputs.items()}
    prior_imports = c.imports

    def imports(module, path):
        if module in inputs:
            d, src, _ = inputs[module]
            same(c.NATIVE[module], (d, [src], []), "unexpected syntax-only import")
            return ["Theseus.Syntax"]
        return prior_imports(module, path)

    c.imports = imports
    c.ENGINES |= set(modules)
    c.SUPPORT = [*c.SUPPORT, "tests.framework.PackageScope"]
    c.TOOLS = [*c.TOOLS, folder + "commands.sha256", folder + "inference.sha256"]
    if name == "mutable-vc":
        c.TOOLS.extend([folder + "imports.sha256", *(folder + m + ".lean" for m in inputs)])


def inference_roles(name, case):
    """Require exactly the registered engine, translations, applications and audit cut."""
    folder, inputs, modules = INFERENCE[name]
    mutable = name == "mutable-vc"
    kind = "mutable" if mutable else "scalar"
    root = JOBS[name][2]
    graph = case["graph"]
    same(case["root"], root, kind + " root")
    same(case["native"], {n: dict(definition=d, files=[src], flags=[])
                          for n, (d, src, _) in inputs.items()}, kind + " translations")
    shared = ["Theseus.Framework." + m for m in modules]
    bind, range_call, mode, orders, read, call, *rest = shared
    if mutable:
        laws, entry, syntax, flow, arrays, vc, infer = rest
    else:
        syntax, flow, laws, search, suffix, run_length, extrema, subarray, excursion, window, distance, for_loop, stops, window_search, infer = rest
    analysis = {syntax: ["Theseus.Syntax", "Lean.Elab.ConfigEval.Instances", "Lean.Meta.Reduce"],
                flow: [syntax]}
    rules = {bind: ["Theseus.Framework.RangeFrame", "Theseus.Framework.Select", "Theseus.Logic.ReturnRules"],
             range_call: ["Theseus.Framework.RangeRules", bind],
             mode: [range_call, "Theseus.Framework.SelectionMode"],
             orders: [mode], read: [mode], call: [bind, orders, read]}
    if mutable:
        engine = {**rules, entry: [call], **analysis, arrays: ["Std"], vc: [arrays, "Lean"],
                  laws: [call], infer: [entry, flow, vc, laws]}
    else:
        engine = {**analysis, **rules, laws: [call], search: [read], stops: [search, laws, call], suffix: [laws],
                  run_length: [suffix], extrema: [laws], subarray: [extrema], excursion: [extrema], window: [extrema],
                  window_search: [stops, window], distance: [suffix],
                  for_loop: [read, "Theseus.Logic.Compound"],
                  infer: [flow, laws, search, stops, suffix, run_length, extrema, subarray, excursion, window_search, distance, for_loop]}
    for mod, deps in engine.items():
        same(graph[mod]["imports"], deps, mod + " inputs")
        path = mod.replace(".", "/") + ".lean"
        same((graph[mod]["base"], graph[mod]["path"]), (".", path), kind + " engine source")
        if mutable:
            # Frame and List.reverse also name generic rules and data operations.
            require(not re.search(r"\b(?:_Z\d|(?:Demo|Flag|Transfer|Reverse|Partition|Remove|Fill|"
                                  r"FlagProgram|FrameProgram|TransferProgram|dutch_flag|fill_count|"
                                  r"remove_if|stamp)\b)", (c.ROOT / path).read_text()),
                    "mutable demo in shared engine " + mod)
    roles, apps, labels = {}, [], []
    for program, (_, _, proofs) in inputs.items():
        roles[program] = ["Theseus.Syntax"]
        for mod, cases in proofs.items():
            roles[mod] = [infer, program]
            apps.append(mod)
            labels.extend(cases.split())
            text = (c.ROOT / (folder + mod + ".lean")).read_text()
            same(re.findall(r"^namespace (Demo\.[\w.]+)$", text, re.M), cases.split(), kind + " applications")
    roles.update({"tests.framework.KernelDeps": ["Lean"],
                  "tests.framework.AuditModules": ["tests.framework.KernelDeps"],
                  "tests.framework.AuditParts": ["tests.framework.AuditModules"],
                  "tests.framework.PackageScope": ["tests.framework.AuditParts"],
                  root: [*apps, "tests.framework.PackageScope"]})
    isolated_roles(case, roles)
    same(case["order"], [*engine, *roles], kind + " build order")
    for mod in roles:
        if mod in inputs:
            expected = ("@translations", mod + ".lean")
        elif mod in apps or mod == root:
            expected = (folder.rstrip("/"), folder + mod + ".lean")
        else:
            expected = (".", mod.replace(".", "/") + ".lean")
        same((graph[mod]["base"], graph[mod]["path"]), expected, mod + " source")
    require(not any(m.startswith(("Theseus.Applications.", "Theseus.Library.")) for m in graph)
            and "Theseus.Framework.MutableBridge" not in graph, "unrelated proof in " + kind + " inference")
    same(sorted(m for m in graph if graph[m]["compile"]), sorted(case["order"]), kind + " compiled modules")
    audit = (c.ROOT / graph[root]["path"]).read_text()
    same(sorted(re.findall(r"\(`(Demo\.[\w.]+), \d+,", audit)), sorted(labels), kind + " audit roots")
    pins = [("commands", folder, [m + ".lean" for m in apps]),
            ("inference", "", [m.replace(".", "/") + ".lean" for m in shared])]
    if mutable:
        sources = {src: c.digest(c.ROOT / src) for _, src, _ in inputs.values()}
        paths = [Path(src).name for src in sources] + [m + ".lean" for m in inputs]
        pins.append(("imports", folder, paths))
        for mod in inputs:
            driver.replay.verify_native(case["native"][mod], c.ROOT / (folder + mod + ".lean"), sources)
    for pin, base, paths in pins:
        same((c.ROOT / (folder + pin + ".sha256")).read_text().splitlines(),
             [c.digest(c.ROOT / (base + p)) + "  " + p for p in paths], kind + " " + pin + " pins")


def register_family(name):
    _, _, group, _, imports, _ = FAMILIES[name]
    require(imports.keys().isdisjoint(c.FLAT) and imports.keys().isdisjoint(c.NATIVE),
            "ambiguous proof family")
    c.FLAT = {**c.FLAT, **dict.fromkeys(imports, T + group)}
    if name in ("queue-endpoint", "residual-queue"):
        header = c.LIB + "/queue.hpp"
        for suffix, inputs in (("Library", [header]), ("A", [c.LIB + "/queue_a.cpp", header]),
                               ("B", [c.LIB + "/queue_b.cpp", header])):
            translated = c.ROOT / f"Theseus/Library/Queue/{suffix}.lean"
            same([line for line in translated.read_text().splitlines() if line.startswith("-- examples/")],
                 [f"-- {src} SHA256 {c.digest(c.ROOT / src)}" for src in inputs], "queue translation")
        c.TOOLS = c.TOOLS + [header, c.LIB + "/queue_a.cpp", c.LIB + "/queue_b.cpp"]
    if name == "residual-queue":
        c.ENGINES |= {"Residual", "ResidualMode", "ResidualLink", "Revalidate", "MethodRefinement"}
        c.NATIVE = dict(c.NATIVE, EraseInput=("InvokeCases.erase", [T + "erase.cpp"], []))
        old_imports = c.imports

        def syntax_only(module, path):
            return ["Theseus.Syntax"] if module == "EraseInput" else old_imports(module, path)

        c.imports = syntax_only


def family_roles(name, case):
    _, _, group, root, imports, _ = FAMILIES[name]
    graph = case["graph"]
    same(case["root"], root, "proof family root")
    require(case["order"][-1] == root, "expected final proof audit")
    for mod, deps in imports.items():
        entry = graph.get(mod)
        require(entry and entry["compile"] and entry["base"] == T + group and
                entry["path"] == T + group + "/" + mod + ".lean", "wrong proof source " + mod)
        same(entry["imports"], deps.split(), "proof inputs " + mod)
    if name == "residual-queue":
        same(case["native"], {"EraseInput": dict(definition="InvokeCases.erase",
              files=[T + "erase.cpp"], flags=[])}, "residual translation")
    if name == "checksum-edges":
        same(sorted(case["native"]), ["Program", "RecurrenceSource", "StrideSource"], "checksum translations")
    for arm, forbidden in {
        "queue-endpoint": [("EndpointResult", "EndpointLinked RefineQueue Theseus.Library.Queue.Implementation"),
                           ("EndpointAudit", "EndpointWitness")],
        "residual-queue": [("ResidualCalls", "ResidualQueue Theseus.Library.Queue.Implementation"),
                           ("ResidualQueueLink", "Theseus.Applications.QueueTransitions")],
        "checksum-edges": [("ChecksumBridge", "tests.framework.pure.ChecksumCertificate "
                                               "tests.framework.pure.DispatchChecksum")],
        "commit-ledger": [("ProtocolLive", "ProtocolCommitLink ProtocolLink ProtocolCases"),
                          (root, "ProtocolWitness ProtocolPaths Theseus.Library.Concurrent.FifoWitness "
                                 "Theseus.Applications.CellWitness")],
    }[name]:
        require(closure(graph, arm).isdisjoint(forbidden.split()), "unexpected dependency of " + arm)


@contextmanager
def register(name):
    """Use the existing single-case driver without changing its panel or other jobs."""
    _, _, root, required = JOBS[name]
    old = c.CASES, c.FLAT, c.SUPPORT, c.ENGINES, c.NATIVE, c.TOOLS, c.imports
    try:
        if name in c.PLAN:
            same(root, c.PLAN[name], "registered panel root")
        else:
            c.CASES = {**c.CASES, name: root}
            flat = {m: str(Path(T) / group) for group, names in FLAT.items() for m in names.split()}
            require(not set(flat).intersection(c.FLAT), "ambiguous phase registration")
            c.FLAT = {**c.FLAT, **flat}
            c.SUPPORT = c.SUPPORT + ["tests.framework." + m for m in DOTTED.split()]
            c.ENGINES = c.ENGINES | set(ENGINES.split())
            if name in FAMILIES:
                register_family(name)
            if name == "matching":
                c.SUPPORT = c.SUPPORT + ["tests.framework.invoke.Check"]
                c.ENGINES |= {"Invoke", "InvokePlan", "InvokeCell", "InvokeStore"}
            if name in ("active-cut", "active-frame"):
                source = "examples/library/body_failure.cpp"
                lines = (c.ROOT / "Theseus/Library/Recovery/Body.lean").read_text().splitlines()
                same([s for s in lines if s.startswith("-- Source SHA256 ")],
                     ["-- Source SHA256 " + c.digest(c.ROOT / source)], "stale active failure input")
                c.TOOLS = c.TOOLS + [source]
            if name in ("interleaved", "linked-room"):
                header = "examples/library/int_list.hpp"
                client, program = (("Interleaved", "examples/library/list_interleaved.cpp")
                                   if name == "interleaved" else ("Program", "examples/library/list.cpp"))
                for file, inputs in (("Library", [header]), (client, [program, header])):
                    source = (c.ROOT / f"Theseus/Library/IntList/{file}.lean").read_text().splitlines()
                    for path in inputs:
                        marker = f"-- {path} SHA256 {c.digest(c.ROOT / path)}"
                        require(source.count(marker) == 1, f"stale {name} input")
                c.TOOLS = c.TOOLS + [header, program]
            if name in ("finite-outcome", "finite-open"):
                c.ENGINES |= {"FiniteOutcome"}
            if name == "finite-open":
                c.ENGINES |= {"PublicEntry"}
                c.SUPPORT = c.SUPPORT + ["tests.framework.PackageScope"]
                c.NATIVE = dict(c.NATIVE, OpenEntry=stack.GENERATED)
                c.TOOLS = c.TOOLS + [stack.FIXTURES, stack.PROVIDER]
            if name in INFERENCE:
                register_inference(name)
            if name == "erase-helper":
                c.ENGINES |= {"Invoke", "InvokePlan", "InvokeCell", "InvokeStore"}
            if name == "invoke-depth":
                c.ENGINES |= {"InvokeStore"}
            if name == "spec-ownership":
                c.ENGINES |= {"SpecCheck", "SpecCheckMode"}
            if name == "moved":
                original = "examples/library/award.hpp"
                marker = f"-- {original} SHA256 {c.digest(c.ROOT / original)}"
                source = (c.ROOT / "Theseus/Library/Tutorial/Library.lean").read_text()
                require(source.splitlines().count(marker) == 1, "stale Award source")
                c.TOOLS = c.TOOLS + [original]
                c.SUPPORT = c.SUPPORT + ["tests.framework.diagnostics." + n for n in ("Probe", "Site")]
                c.NATIVE = dict(c.NATIVE, Moved=("Theseus.Tests.Diagnostics.shifted",
                    [T + "diagnostics/moved.hpp"], ["--library", "--declarations"]))
            if name == "count":
                unit = generate.UNITS["A"]
                command = unit.command(Path("A.lean"))
                c.NATIVE = dict(c.NATIVE, A=(unit.name, unit.sources(), command[6:]))
                c.TOOLS = c.TOOLS + [D + "pair/generate.py"]
            if name in ("physical", "joint", "separate", "agreement", "manual", "explicit",
                        "physical-scan", "owned-progress", "partial-combinations"):
                marker = f"-- {PARTIAL} SHA256 {c.digest(c.ROOT / PARTIAL)}"
                require((c.ROOT / LIBRARY).read_text().splitlines().count(marker) == 1,
                        "stale partial header, require native readback")
                c.TOOLS = c.TOOLS + [PARTIAL]
        case = c.case(name)
        if name in FAMILIES:
            family_roles(name, case)
        if name == "auxiliary-binary":
            binary_roles(case)
        if name == "finite-open":
            stack.check_plan(case)
        require(set(required.split()) <= set(case["order"]), f"lost controls or applications in {name}")
        if name in ("active-cut", "active-frame", "linked-room"):
            same(case["root"], root, "isolated root")
            if name == "linked-room":
                linked_roles(case)
            else:
                active_roles(case)
        if name == "checksum-linear":
            checksum_roles(case)
        if name in INFERENCE:
            inference_roles(name, case)
        if name == "matching":
            same(case["graph"][root]["imports"], ["MatchQueue", "MatchUnique", "tests.framework.AuditParts",
                                                   "tests.framework.invoke.Check"], "matching scope")
            for shape, other in (("Queue", "Unique"), ("Unique", "Queue")):
                imports = case["graph"]["Match" + shape]["imports"]
                require("Refine" + shape in imports and "Theseus.Framework.SpatialPlan" in imports
                        and "Match" + other not in imports and "Refine" + other not in imports,
                        "crossed matching imports")
        if name == "interleaved":
            graph = case["graph"]
            require(closure(graph, "OpenClear").isdisjoint({"Interleaved", "Destructor",
                    "Theseus.Applications.ChainAPI", "tests.framework.JointDrain"}), "open clear imports provider")
            require(closure(graph, "DualClear").isdisjoint({"JointResults", "DestructorAudit",
                    "Theseus.Applications.ChainCallerWitness", "Theseus.Applications.ChainCallerNative"}),
                    "premature interleaved witness or result")
            same(graph["JointResults"]["imports"],
                 ["DualClear", "Theseus.Applications.ChainCallerWitness"], "joint witness boundary")
        if name == "finite-outcome":
            c.interfaces("finite", case["graph"], case["order"])
            require(closure(case["graph"], root).isdisjoint({"StackAudit", "StackControls"}),
                    "old stack result visible")
        if name == "direct-adapters":
            for shape in ("Queue", "Unique"):
                bridge = "Direct" + shape
                public = case["graph"][bridge]["imports"]
                expected = ["ClientA", "ClientB"] if shape == "Queue" else ["Client"]
                same(public, [f"Theseus.Library.{shape}." + m for m in expected], "public adapter")
                require(case["order"].index(bridge + "Link") < case["order"].index("DirectControls"),
                        "adapter without installation")
        if name == "spec-ownership":
            order = case["order"]
            require(all(order.index(m) < order.index("UniqueWitness") for m in
                        ["OwnedLink", "OwnedTotal", "OwnedCorrect"]), "witness exposed before ownership proofs")
            same(case["graph"]["OwnedRelease"]["imports"],
                 ["Theseus.Library.Unique.Contract", "Theseus.Library.Dynamic.Events"], "release inputs")
        if name == "owned-progress":
            require(case["order"].index("OwnedProgressInvoke") < case["order"].index("tests.framework.PhysicalCalls"),
                    "reference calls exposed before drain")
        if name == "chain-compare":
            for arm in ("Manual", "Library", "Search"):
                same(case["graph"]["ChainCompare" + arm]["imports"], ["ChainCompareLaw"],
                     "chain helper inputs")
        if name == "physical-scan":
            require(case["order"].index("PhysicalInvoke") < case["order"].index("tests.framework.PhysicalCalls"),
                    "reference calls exposed before reconstructed scan")
        if name in ("manual", "explicit"):
            same(case["graph"][root]["imports"], ["tests.framework.partial.Separate"], f"{name} loop imports")
            peer = "Explicit" if name == "manual" else "Manual"
            require("tests.framework.partial." + peer not in case["graph"], "crossed loop comparison")
        if name == "release-frame":
            same(case["graph"]["ProtocolFrame"]["imports"], ["Theseus.Framework.ProtocolSafety"],
                 "first release assumptions")
            same(case["graph"]["ProtocolFrameLink"]["imports"], ["ProtocolFrame", "ProtocolLink"],
                 "concrete frame links")
            graph = case["graph"]
            require(case["order"].index("ProtocolEnumeration") < case["order"].index("ProtocolLink"),
                    "application exposed before generic schedule proof")
            same(graph["ProtocolDelivery"]["imports"], ["ProtocolFrame"], "delivery assumptions")
            same(graph["ProtocolRealize"]["imports"],
                 ["ProtocolEnumeration", "ProtocolCompressed", "ProtocolFinish"], "realization links")
            same(graph[root]["imports"], ["ProtocolCases", "ProtocolFrameAudit"], "realization audits")
            require(closure(graph, "ProtocolEnumeration").isdisjoint(
                {"ProtocolLink", "ProtocolFrameLink", "ProtocolFinish", "ProtocolCompressed",
                 "Theseus.Applications.QueueParallel", "Theseus.Applications.CellSafety"}),
                "concrete example in generic schedule proof")
            require(closure(graph, root).isdisjoint(
                {"ProtocolWitness", "ProtocolPaths", "Theseus.Applications.CellWitness",
                 "Theseus.Library.Concurrent.FifoWitness", "Theseus.Library.Concurrent.CellWitness"}),
                "prior scheduler witness")
        if name == "clients":
            client_roles(case)
        if name == "agreement":
            audit = (c.ROOT / case["graph"][root]["path"]).read_text()
            parts = audit.split("checkParts (← getEnv) [")
            require(len(parts) == 2, "missing or repeated joint audit")
            same(re.findall(r"`([a-zA-Z0-9_.]+)", parts[1].split("]", 1)[0]),
                 AGREEMENT.split(), "joint audit scope")
        if name == "growth-combinations":
            graph = case["graph"]
            same(graph["InteractionClient"]["imports"], ["GrowthClient", "GrowthProvider", "InteractionCleanup"],
                 "growth wrapper imports")
            same(graph["InteractionLink"]["imports"], ["InteractionClient", "InteractionCleanupRun"],
                 "growth operation imports")
            witness = "Theseus.Library.Mini.Witness"
            same(graph[root]["imports"], ["InteractionLink", witness, "tests.framework.AuditParts"],
                 "growth witness inputs")
            require(witness not in closure(graph, "InteractionLink"), "early growth witness")
            require("GrowthLink" not in graph and "GrowthWitness" not in graph, "old growth result")
        if name == "growth-traversal":
            require("GrowthProvider" not in case["graph"] and "InteractionCleanup" not in case["graph"],
                    "cleanup in traversal")
        if name == "partial-combinations":
            same(case["graph"]["tests.framework.partial.Interaction"]["imports"],
                 ["tests.framework.partial.InteractionCleanup", "tests.framework.partial.Manual"],
                 "partial cleanup providers")
        if name == "bookkeeping":
            bookkeeping_roles(case)
        if name == "equal":
            same(case["graph"]["ProtocolEqual"]["imports"], ["ProtocolPaths", "Theseus.Framework.ProtocolReturns"],
                 "return identity imports")
            same(case["graph"]["ProtocolEqualLink"]["imports"], ["ProtocolEqual", "ProtocolWitness"],
                 "return identity link")
            require(case["order"].index("ProtocolEqual") < case["order"].index("ProtocolWitness"),
                    "witness exposed before equal payload proof")
        yield case
    finally:
        c.CASES, c.FLAT, c.SUPPORT, c.ENGINES, c.NATIVE, c.TOOLS, c.imports = old


# Existing standalone entry points keep their own preparation, checks and
# output schemas. @ names are *positional* absolute paths, never shell text.
PYTHON = "python3 -I -B "
P = PYTHON + D
PROBE = T + "invoke/Diagnostics.lean"
VERDICTS = T + "invoke/CheckDiagnostics.lean"
CONFIRM = "two causes, one source site, repaired, zero extraneous goals, four report controls rejected"
SAMPLES = tuple((axis, n, "eager" if (axis, n) == ("prefix", 1) else "lazy")
                for axis in ("calls", "live", "branches", "prefix") for n in (1, 2, 4, 8, 16)
                if (axis, n) != ("prefix", 16))
CALLS = {
    "matrix": (0, "controls", P + "matrix/test_check.py"),
    "panel": (0, "noise impact", P + "panel/test_panel.py"),
    "overlap-controls": (0, "overlap", P + "pilot/test.py"),
    "pilot": (0, "overlap", P + "pilot/run.py check @pilot --generated @fixtures"),
    "events": (1, "diagnose", PYTHON + "-W error tests/framework_inspect.py"),
    "write": (1, "extract match", PYTHON + "-W error tests/framework_spatial.py @new"),
    "direct": (1, "record-loop record-map record-reuse", "lake env leanchecker -v Direct"),
    "shared": (1, "record-loop record-map record-reuse record-change",
               "lake env leanchecker -v Theseus.Framework.Dependencies Shared SharedLoops SharedAudit"),
    "record-policy": (1, "record-reuse record-change", "lake env leanchecker -v PolicyInput PolicyDirect "
                      "SharedPolicy PolicyAnswers SharedPolicyAudit"),
    "record-prices": (1, "record-loop record-map record-reuse record-change", P + "pair/shared-cost/check.py"),
    "record-controls": (1, "record-change", P + "pair/shared-cost/test.py"),
    "view-cost": (2, "adapter", P + "view-cost/count.py"),
    "view-cost-controls": (2, "adapter", P + "view-cost/test.py"),
    "partial-source": (3, "physical joint",
                       f"{c.BINARY} import {PARTIAL} {LIBRARY} --name Theseus.Tests.JointPartial.program "
                       "--library --declarations"),
    "interaction-costs": (4, "loop-cleanup", P + "interaction_costs.py"),
    "discovery": (5, "infer candidate", "bash " + T + "discovery/verify.sh @new"),
    "scalar-discovery": (5, "infer candidate", "bash " + T + "discovery/strong/verify.sh @new"),
    "region-discovery": (5, "infer candidate", "bash " + T + "discovery/regions/verify.sh @new"),
    "scalar-discovery-cost": (5, "infer", P + "scalar-cost/strong.py @build"),
    "region-discovery-cost": (5, "infer", P + "scalar-cost/regions.py @build"),
    "proof-tokens": (6, "structural", PYTHON + "scripts/test_proof_tokens.py"),
    "join": (6, "join combine", "lake env leanchecker -v Theseus.Framework.Join JoinGate JoinOwner "
             "JoinIterator JoinOwnerLink JoinOwnerWitness JoinIteratorControls JoinControls JoinIteratorCompare "
             "JoinOwnerCompare JoinSaved JoinIteratorLink JoinDeps JoinClosure"),
    "residual": (6, "specialize", "leanchecker -v Theseus.Framework.Residual Theseus.Framework.ResidualMode "
                 "ResidualPrograms ResidualOperations ResidualControls ResidualAudit "
                 "Theseus.Framework.ResidualLink ResidualQueue ResidualQueueAudit ResidualCosts ResidualCostAudit "
                 "ResidualEraseCaller ResidualErase ResidualEraseRun ResidualEraseChecks ResidualEraseAudit"),
    "shadow": (6, "shadow", P + "occurrences/run.py check @shadow --pilot @pilot"),
    "shadow-controls": (6, "shadow", P + "occurrences/test.py @shadow"),
    "prefix-16-timeout": (6, "stress-prefix",
                          P + "stress/test_timeout.py @catalog @sample prefix 16 lazy --support @support"),
    **{f"{axis}-{n}": (6, f"stress-{axis}",
        P + f"stress/check.py @catalog @sample {axis} {n} {arm} --support @support")
       for axis, n, arm in SAMPLES},
    **{f"{axis}-{n}-{action}": (6, f"stress-{axis}",
        P + f"stress/{script}.py @catalog @sample {axis} {n} {arm} --support @support "
            f"--observation @observation --record {dest}")
       for axis, n, arm in SAMPLES
       for action, script, dest in (("pair", "pair", "@new"), ("review", "test_pair", "@record"))},
    "pair": (8, "substitution composition map", P + "pair/generate.py check @pair"),
    "transport": (8, "map transport", "bash " + D + "pair/proofs.sh @pair @new"),
    "routes": (8, "composition map transport", "bash " + D + "pair/routes.sh @build @new"),
    "route-costs": (8, "transport", P + "pair/route_costs.py"),
    "substitution-cost": (8, "substitution", P + "pair/substitution-cost/count.py"),
    "substitution-controls": (8, "substitution", P + "pair/substitution-cost/test.py"),
    "shifted-getter": (8, "composition map transport", "leanchecker -v Getter GetterResults GetterAudit"),
    "protocol-costs": (10, "counters prefix protected", P + "protocol_costs.py"),
    "lowering": (9, "binding lowering", PYTHON + T + "lowering/project.py @new --check --orders"),
    "exit-stores": (9, "lowering", "leanchecker -v tests.framework.lowering.ExitSites "
                    "tests.framework.lowering.ExitSitesAudit"),
    "tick-binding": (9, "binding", "leanchecker -v tests.framework.lowering.TickBinding "
                     "tests.framework.lowering.TickBindingAudit"),
    "edits": (11, "invalidation edit", P + "pair/edits.py @pair @new"),
    "reuse": (11, "invalidation reuse", "bash " + D + "pair/reuse.sh @pair @proofs @edits @new"),
    "choice": (11, "reuse edit", P + "choice/check.py @probes --lean-path @paths"),
    "choice-controls": (11, "reuse edit", P + "choice/test.py @probes --lean-path @paths"),
    "warm": (11, "reuse edit invalidation", P + "warm/trial.py @new"),
    "warm-review": (11, "reuse edit invalidation", P + "warm/review.py @work"),
    "warm-records": (11, "edit", P + "warm/test_buildlog.py @work"),
    "warm-controls": (11, "invalidation", P + "warm/test_trial.py"),
    "warm-costs": (11, "edit", P + "warm/test_metrics.py"),
    "ranked": (11, "edit invalidation reuse", P + "warm/ranked.py @base @helpers @client @new"),
    "ranked-check": (11, "edit invalidation reuse", P + "warm/check_ranked.py @work"),
    "ranked-controls": (11, "edit invalidation reuse", P + "warm/test_ranked.py @work"),
    "command-cost": (11, "edit reuse", P + "warm/whole.py @ranked @new"),
    "command-cost-check": (11, "edit reuse", P + "warm/check_whole.py @ranked @work"),
    "command-terms": (11, "edit reuse", P + "warm/compare_whole.py run @ranked @work @new"),
    "command-terms-check": (11, "edit reuse", P + "warm/compare_whole.py check @ranked @work @logs"),
    "command-cost-controls": (11, "edit reuse", P + "warm/test_whole.py @ranked @work @logs"),
    "current-binding": (11, "invalidation reuse", "leanchecker -v BindingRead BindingCount BindingReset BindingAudit"),
    "bound": (11, "edit invalidation reuse", P + "warm/bound.py run @ranked @meter @new"),
    "bound-check": (11, "edit invalidation reuse", P + "warm/bound.py check @ranked @meter @work --against @observation"),
    "bound-controls": (11, "edit invalidation reuse", P + "warm/test_bound.py @ranked @meter @work"),
    "editor": (11, "editor", P + "editor/check.py @maintenance @snapshots"),
    "maintenance": (11, "invalidation", P + "maintenance/test_maintenance.py @maintenance"),
    "prune-controls": (11, "prune", "python3 -B " + T + "pruning/test_prune.py"),
    "diagnostic-test": (11, "diagnostic-test", "lake env lean -j1 " + PROBE),
    "diagnostic-panel": (11, "public diagnostic-test", "bash " + T + "diagnostics/panel.sh @invoke @paths @new"),
    "diagnostic-review": (11, "public diagnostic-test", "bash " + T + "diagnostics/panel.sh --check @panel"),
    "public-spans": (11, "public", PYTHON + "-W error " + D + "applications/costs/spans.py"),
    "public-spans-controls": (11, "public", PYTHON + "-W error " + D + "applications/costs/test_spans.py"),
    **{"one-" + job: (11, "invoke", f"lake env lean -j1 --run {T}invoke/One.lean {job} @new")
       for job in ("award", "erase", "queue", "unique", "combined")},
    "invoke": (11, "invoke", "python3 -B " + D + "invoke-audit/audit.py @records"),
    "invoke-controls": (11, "invoke", "python3 -B " + D + "invoke-audit/tests.py @records"),
    "spec": (11, "specification", "lake env bash " + T + "specification/check.sh @spec"),
    "spec-check": (11, "specification", P + "spec-audit/check.py @spec @inspection"),
    "spec-controls": (11, "specification", P + "spec-audit/test.py @spec @inspection"),
    **{"controls-" + target: (13, "packages", P + f"package-audit/test.py {target} @project @build")
       for target in ("A", "B", "Both")},
    **{"package-" + target: (13, "packages", P + f"package-audit/check.py verify {target} @project @build")
       for target in ("A", "B", "Both")},
    **{"occurrences-" + target: (13, "packages", P + f"package-audit/occurrences.py {target} @build @observation")
       for target in ("A", "B", "Both")},
    **{"occurrences-controls-" + target:
       (13, "packages", P + f"package-audit/test_occurrences.py {target} @build @observation")
       for target in ("A", "B", "Both")},
    "finite-cost": (12, "automatic", P + "finite-cost/check.py @build"),
    "finite-cost-controls": (12, "automatic", P + "finite-cost/test.py @build"),
    "finite-public": (12, "automatic", "bash " + T + "stack-entry/check.sh @stack @public @new"),
    "open-cost": (12, "automatic", P + "finite-cost/open.py @build @entry"),
    "open-cost-controls": (12, "automatic", P + "finite-cost/test_open.py @build @entry"),
    "bad-supply": (13, "workflow", "bash " + D + "edit-package/bad.sh @tool @edited @new"),
    "bad-supply-check": (13, "workflow", P + "package-audit/bad_supply.py @edited @rejected"),
    "bad-supply-controls": (13, "workflow", P + "package-audit/test_bad_supply.py @edited @rejected"),
    "relink": (13, "workflow", P + "package-audit/relink.py @original @prior @installed @relinked "
               "--portable @portable --rebuilt @rebuilt"),
    "projected": (13, "workflow", "bash " + D + "edit-package/project.sh @tool @edited @new"),
    "projected-check": (13, "workflow", P + "package-audit/projected.py @original @prior @edited @projection"),
    "projected-controls": (13, "workflow", P + "package-audit/test_projected.py @original @prior @edited @projection"),
    "projected-original": (13, "workflow", "bash " + D + "edit-package/project.sh @tool @original @prior @new"),
    "projected-pair": (13, "workflow", P + "package-audit/projected.py @original @prior @edited @projection "
                       "--initial @initial"),
    "projected-pair-controls": (13, "workflow", P + "package-audit/test_projected.py @original @prior @edited "
                                "@projection --initial @initial"),
    "workflow-plan": (13, "workflow", P + "development/workflow.py plan @new"),
    "workflow-run": (13, "workflow", P + "development/workflow.py run @new"),
    "workflow-check": (13, "workflow", P + "development/workflow.py check @trial"),
}
# Each prepared command needs the complete ordered search path as one argument.
PREPARED = {"direct", "shared", "record-policy", "join", "residual", "exit-stores", "tick-binding",
            "one-erase", "one-combined", "warm", "shifted-getter", "current-binding"}
# Cross-references are pointers to the original job, never a second run.
RELATED = {
    2: {"operators": ["seek", "clients", "count"]},
    3: {"physical": ["physical-scan", "owned-progress"]},
    4: {"loop-cleanup": ["separate"]},
    5: {"infer": ["checksum-edges"], "recurrence": ["checksum-edges"]},
    7: {"pure": ["mutable-vc", "discovery", "scalar-discovery", "region-discovery"]},
    8: {"composition": ["package-A", "package-B", "package-Both"]},
    11: {"tutorial-preparation": ["package-Both", "relink"]},
}
LIMITS = [
    "Policy and schedule controls only. No preservation, A5 confirmation or matched measurements.",
    "Local inspections, stores and shared record replay only. No full failure or mutation denominator.",
    "Public representations and projection examples. No complete adapter or refinement experiment.",
    "Fixed scan, drain, early stop and potential controls. No matched input or cost comparison.",
    "Selected lifetime and growth paths. No exhaustive cleanup or generated campaign.",
    "Public inference, contract-only discovery, mixed progress and three relinking proofs. No promotion decision.",
    "Selected plans, prepared shadows and six matched input pairs. No scaling sweep or shared default.",
    "Local arithmetic and equality checks. No panel-wide dispatch comparison.",
    "Algorithm applications, pair bindings and local transport only. Full package claims are separate.",
    "Pinned for statements only. The Clang JSON projection remains trusted.",
    "Published cell and FIFO examples within one protocol. No general inference claim.",
    "Public diagnostic panel, source spans and selected edits. No human trials, paired medians or integration freeze.",
    "Finite public stack only. No reserved cases, unseen transfer or promotion.",
    "Checks local package records and links the projected client before and after the edit. No acceptance credit.",
]


def description(number):
    require(type(number) is int and 0 <= number < len(LIMITS), "unknown phase")
    matrix_rows = [r["id"] for r in matrix.load()["rows"] if r["phase"] == number]
    jobs = {}
    for name, (phase, rows, root, controls) in JOBS.items():
        if phase == number:
            jobs[name] = dict(rows=rows.split(), driverRoot=root, required=controls.split())
    for name, (phase, rows, command) in CALLS.items():
        if phase != number:
            continue
        require(name not in jobs, "ambiguous phase selector")
        argv = command.split()
        for token in argv:
            if token.endswith((".py", ".sh", ".lean", ".hpp")):
                require((c.ROOT / token).is_file(), f"missing command input {token}")
        jobs[name] = dict(rows=rows.split(), argv=argv,
                          inputs=(["@paths"] if name in PREPARED else []) + [s for s in argv if s.startswith("@")])
        if name == "diagnostic-test":
            jobs[name].update(inputs=["@new"], checker=["lake", "env", "lean", "-j1", "--run", VERDICTS,
                                                      "@new/probe.log"], sources=diagnostic_inputs(False))
    related = {row: [dict(phase=(JOBS.get(n) or CALLS[n])[0], job=n) for n in names]
               for row, names in RELATED.get(number, {}).items()}
    covered = {row for job in jobs.values() for row in job["rows"]} | related.keys()
    require(jobs and covered <= set(matrix_rows), "invalid matrix row assignment")
    return dict(phase=number, credit=False, jobs=jobs, related=related, scope=LIMITS[number],
                unassigned=[row for row in matrix_rows if row not in covered])


def select(number, name, internal):
    job = description(number)["jobs"].get(name)
    require(job and ("driverRoot" in job) == internal, "wrong phase, command kind or job name")
    return job


def diagnostic_inputs(installed):
    """Pin the reviewed probe and four typed mutations. Follow project imports only."""
    files = {PROBE, VERDICTS, "lean-toolchain", "lake-manifest.json", "lakefile.toml"}
    todo = c.imports("Diagnostics", PROBE)
    same(todo, ["Theseus.Applications.OwnerRegistration", "Theseus.Library.Unique.ProgramB",
                "Theseus.Framework.InvokeDiagnose"], "diagnostic imports")
    same(c.imports("CheckDiagnostics", VERDICTS), ["Lean"], "diagnostic checker imports")
    while todo:
        mod = todo.pop()
        if mod.split(".")[0] in c.EXTERNAL:
            continue
        _, source = c.source(mod)
        if source in files:
            continue
        files.add(source)
        todo.extend(c.imports(mod, source))
        if installed:
            files.add(c.PREBUILT + "/" + c.obj(mod))
    cpp = ["examples/library/unique_b.cpp", "examples/library/unique_int.hpp"]
    pins = {s: c.digest(c.canonical(c.ROOT / s)) for s in sorted(files.union(cpp))}
    for s, expected in [
        (PROBE, "d71d36c3fe71e207cb2a1e78b8dfef6a150fcba3242d745959ed8250af0daff0"),
        (VERDICTS, "ed65fca104dd35e5117fd814f76ccf4b7b3c0a1b13af1b75e6d1f39b22941a17"),
        ("Theseus/Framework/InvokeDiagnose.lean", "7bab4f4d9c49dcc4cd362abfa0a2d187de2bb6af453e641d4d17e809d23d19b3"),
    ]:
        same(pins[s], expected, "scripted diagnostics " + s)
    native = (c.ROOT / "Theseus/Library/Unique/ProgramB.lean").read_text()
    same([s for s in native.splitlines() if s.startswith("-- examples/")],
         [f"-- {s} SHA256 {pins[s]}" for s in cpp], "diagnostic native source")
    return pins


def diagnostic_rows(output):
    def unique(fields):
        require(len(fields) == len(dict(fields)), "duplicate diagnostic field")
        return dict(fields)
    rows = [json.loads(s, object_pairs_hook=unique) for s in output.splitlines()]
    require(len(rows) == 4, "expected three probes and one cpp_report")
    for row, cause in zip(rows[:3], ("missing-bound", "no-applicable-rule", "none"), strict=True):
        require(isinstance(row, dict) and "first" in row, "expected diagnostic probe")
        count = int(cause != "none")
        first = row["first"]
        require((isinstance(first, dict) and bool(first.get("target"))) if count else first is None,
                "missing residual or residual after repair")
        same(row, dict(schema="theseus.invoke-diagnostic/1", site="examples/library/unique_b.cpp:12:15",
                       cause=cause, proof="probe", obligation="open" if count else "closed",
                       refutation=False, first=first, residuals=count, extraneous=0), "probe result")
    report = rows[-1]
    require(isinstance(report, dict) and set(report) == {"schema", "remaining", "obligations"}
            and isinstance(report["obligations"], list), "expected cpp_report")
    same([report["schema"], report["remaining"], len(report["obligations"])], [1, 1, 1], "cpp_report")
    obligation = report["obligations"][0]
    require(obligation["id"].split(".")[-1] == "root" and obligation["goal"], "missing root repair")


def diagnose(job, folder, env):
    pins = diagnostic_inputs(True)
    same({s: pins[s] for s in job["sources"]}, job["sources"], "diagnostic plan inputs")
    folder.mkdir(mode=0o700)
    (folder / "inputs.json").write_text(json.dumps(pins, sort_keys=True))
    checked = [*job["checker"][:-1], str(folder / "probe.log")]
    for stage, argv in [("probe", job["argv"]), ("checker", checked)]:
        timed_out = False
        try:
            child = subprocess.run(argv, cwd=c.ROOT, env=env, check=False, capture_output=True, timeout=240)
        except subprocess.TimeoutExpired as exc:
            timed_out = True
            child = subprocess.CompletedProcess(argv, 124, exc.stdout or b"", exc.stderr or b"")
        (folder / (stage + ".log")).write_bytes(child.stdout)
        (folder / (stage + ".err")).write_bytes(child.stderr)
        (folder / (stage + ".json")).write_text(json.dumps(dict(argv=argv, status=child.returncode,
                                                                timeout=timed_out)))
        if child.returncode:
            return child.returncode
        require(not child.stderr, f"unexpected {stage} stderr")
        if stage == "probe":
            diagnostic_rows(child.stdout.decode())
        else:
            same(child.stdout.decode().splitlines(), [CONFIRM], "diagnostic control acknowledgement")
    same(diagnostic_inputs(True), pins, "diagnostic inputs during check")
    print(CONFIRM)
    return 0


def invoke(phase, name, values):
    job = select(phase, name, False)
    same(len(values), len(job["inputs"]), "positional argument count")
    bindings = dict(zip(job["inputs"], values, strict=True))
    for key, value in bindings.items():
        for part in value.split(os.pathsep) if key == "@paths" else [value]:
            p = Path(part)
            require(p.is_absolute() and str(p.resolve()) == part, f"use absolute direct paths for {key}")
            if key == "@new":
                require(not p.is_relative_to(c.ROOT) and p.parent.is_dir() and not p.exists(),
                        "choose a new external output")
            elif key == "@catalog":
                require(p.is_file(), "missing stress catalog file")
            elif key == "@entry":
                require(p.is_file() and p.name == "OpenEntry.lean", "missing main projection")
            elif key == "@observation":
                require(p.is_file(), "missing observation file")
            else:
                require(p.is_dir(), f"missing {key}")
    argv = [bindings.get(token, token) for token in job["argv"]]
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "THESEUS_PROJECT", "THESEUS_BASELINE"):
        env.pop(key, None)
    if name in PREPARED:
        env["LEAN_PATH"] = bindings["@paths"]
    if name == "diagnostic-test":
        return diagnose(job, Path(bindings["@new"]), env)
    if "leanchecker" in argv:
        child = subprocess.run(argv, cwd=c.ROOT, env=env, check=False, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True)
        sys.stdout.write(child.stdout)
        if child.returncode == 0:
            framework_replay.replay_outputs(child.stdout.splitlines(), argv[argv.index("-v") + 1:])
        return child.returncode
    return subprocess.run(argv, cwd=c.ROOT, env=env, check=False).returncode


def focus(args):
    select(args.phase, args.name, True)
    with register(args.name):
        if args.mode == "details":
            plan = c.manifest([args.name])
            result = dict(plan, commands=driver.templates(plan, args.fresh), limits=driver.LIMITS)
            if args.name == "finite-open":
                result["objectRoots"] = {s["stage"]: stack.paths(s["stage"])
                                         for s in result["commands"][args.name]}
        else:
            request = argparse.Namespace(mode=args.mode, out=args.out, case=[args.name], suite=None,
                                         fresh=args.fresh)
            result = driver.drive(request)
    return dict(phase=args.phase, job=args.name, credit=False, result=result)


def main():
    require(Path.cwd() == c.ROOT and sys.flags.isolated and sys.dont_write_bytecode,
            "use python3 -IB from the repository root")
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    commands.add_parser("plan").add_argument("phase", type=int, nargs="?")
    for name in ("details", "run", "resume", "check", "call"):
        p = commands.add_parser(name)
        p.add_argument("phase", type=int)
        p.add_argument("name")
        if name == "call":
            p.add_argument("paths", nargs="*")
        else:
            p.add_argument("--fresh", action="store_true")
            if name != "details":
                p.add_argument("out", type=Path)
    args = parser.parse_args()
    if args.mode == "call":
        return invoke(args.phase, args.name, args.paths)
    if args.mode == "plan":
        phases = range(14) if args.phase is None else [args.phase]
        data = dict(schema="theseus.public-phases/1", matrix=matrix.PIN,
                    phases=[description(p) for p in phases])
    else:
        data = focus(args)
    print(json.dumps(data, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError, KeyError, TypeError, IndexError, AttributeError) as exc:
        sys.exit(f"public phase request rejected: {exc}")
