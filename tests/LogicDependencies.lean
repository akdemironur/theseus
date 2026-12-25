import Theseus.Framework.AlgorithmTemplate
import Theseus.Framework.Assembly
import Theseus.Framework.AuxiliaryBinary
import Theseus.Framework.AuxiliaryMode
import Theseus.Framework.ChoiceMode
import Theseus.Framework.ClientSearch
import Theseus.Framework.Dependencies
import Theseus.Framework.DischargePlan
import Theseus.Framework.DiscoverConcrete
import Theseus.Framework.DiscoverFailure
import Theseus.Framework.DiscoverInspect
import Theseus.Framework.DispatchMode
import Theseus.Framework.EmptyMode
import Theseus.Framework.FiniteClient
import Theseus.Framework.FiniteMode
import Theseus.Framework.FiniteOutcome
import Theseus.Framework.FiniteWitness
import Theseus.Framework.Intervals
import Theseus.Framework.InvariantReplay
import Theseus.Framework.InvokeClient
import Theseus.Framework.InvokeCompose
import Theseus.Framework.InvokeDiagnose
import Theseus.Framework.InvokeInstall
import Theseus.Framework.Join
import Theseus.Framework.JointAgreement
import Theseus.Framework.LifetimeGrowth
import Theseus.Framework.LowerCheck
import Theseus.Framework.LowerControl
import Theseus.Framework.MixedTable
import Theseus.Framework.MutableBridge
import Theseus.Framework.NormalizeMeasure
import Theseus.Framework.PhysicalWalk
import Theseus.Framework.Playback
import Theseus.Framework.Potential
import Theseus.Framework.ProofRecall
import Theseus.Framework.PropagationProof
import Theseus.Framework.ProtocolReturns
import Theseus.Framework.ProtocolSafety
import Theseus.Framework.ProtocolSchedule
import Theseus.Framework.ProtocolTotals
import Theseus.Framework.PublicEntry
import Theseus.Framework.ScalarCall
import Theseus.Framework.ScalarInfer
import Theseus.Framework.ScalarPack
import Theseus.Framework.PureHints
import Theseus.Framework.ReceiptFile
import Theseus.Framework.Reconstruction
import Theseus.Framework.RecursiveView
import Theseus.Framework.Refinement
import Theseus.Framework.ResidualLink
import Theseus.Framework.ResidualMode
import Theseus.Framework.SaturateGraph
import Theseus.Framework.SeparateLoop
import Theseus.Framework.SeparationHints
import Theseus.Framework.ShiftInverse
import Theseus.Framework.SpatialPlan
import Theseus.Framework.SpecCheckBranch
import Theseus.Framework.SpecCheckMode
import Theseus.Framework.TransportBody
import Theseus.Framework.UnaryCall
import Theseus.Framework.TreeMeasure
import Theseus.Framework.Wrapped
import Theseus.Framework.Automatic.Series
import Theseus.Framework.Automatic.Together
import Theseus.Applications.Mixed.ClassLink
import Theseus.Applications.Mixed.Link
import Theseus.Applications.Mixed.Witness
import Theseus.Framework.Renewal
import Theseus.Framework.RenewalMode
import Theseus.Applications.AbortExact
import Theseus.Applications.ConversionLink
import Theseus.Applications.ConversionWitness
import Theseus.Applications.StopExact
import Theseus.Framework.CountedMode
import Theseus.Framework.WhileMode
import Theseus.Framework.BranchVC
import Theseus.Applications.ReusingResult
import Theseus.Applications.SeriesResults
import Theseus.Applications.OwnerInside
import Theseus.Applications.OwnerLaunch
import Theseus.Applications.RestoreCompare
import Theseus.Applications.RestoreExact
import Theseus.Applications.ReverseOriginalLink
import Theseus.Applications.QueueOriginalLink
import Theseus.Applications.SeekOriginalLink
import Theseus.Applications.ChainOriginalLink
import Theseus.Applications.ChainCallerCompat
import Theseus.Applications.ChainCallerExact
import Theseus.Applications.CircularOriginalLink
import Theseus.Applications.CircularResults
import Theseus.Framework.VCMode
import Theseus.Applications.SeekResults
import Theseus.Applications.RemitExact
import Theseus.Applications.OwnerClientCompat
import Theseus.Applications.OwnerExact
import Theseus.Framework.Automatic.Observation
import Theseus.Applications.QueueCallerResults
import Theseus.Applications.Slots.Selected
import Theseus.Applications.Seek.ImplementationAt
import Theseus.Applications.Seek.Implementation
import Theseus.Applications.OwnerCompat
import Theseus.Applications.QueueResults
import Theseus.Applications.Growth.Body
import Theseus.Applications.GrowthLink
import Theseus.Applications.ChainLifetime
import Theseus.Applications.ChainOutput
import Theseus.Applications.ChainResult
import Theseus.Applications.ChainPublic
import Theseus.Applications.ReverseCallerResult
import Theseus.Applications.RestoreActivatedLink
import Theseus.Applications.ScopedResults
import Theseus.Applications.ReverseCompat
import Theseus.Applications.ReverseResults
import Theseus.Framework.BranchFrame
import Theseus.Framework.Store
import Theseus.Applications.Spatial
import Theseus.Applications.RestoreLink
import Theseus.Applications.DirectResults
import Theseus.Framework.Method
import Theseus.Framework.Order
import Theseus.Applications.RestoreCleanup
import Theseus.Applications.ClientResults
import Theseus.Applications.Award
import Theseus.Applications.IncrementLink
import Theseus.Applications.Prefix
import Theseus.Applications.Penalty
import Theseus.Library.Concurrent.CellResults
import Theseus.Library.Concurrent.Exclusive
import Theseus.Library.Concurrent.FifoResults
import Theseus.Library.Concurrent.FifoWitnessControl
import Theseus.Library.Concurrent.HistoryExamples
import Theseus.Library.Dynamic.InventoryWitness
import Theseus.Library.Mini.CopySchedule
import Theseus.Library.Mini.FailureObserved
import Theseus.Library.Mini.HistoryExchange
import Theseus.Library.Mini.HistoryResults
import Theseus.Library.Mini.Results
import Theseus.Library.Queue.Contract
import Theseus.Library.Ring.MixedSources
import Theseus.Library.Ring.WeightedTraversal
import Theseus.Library.Tutorial.Results
import Theseus.Library.CatchBlock
import Theseus.Library.Mini.ClientSave
import Theseus.Library.Mini.ClientSource
import Theseus.Library.Mini.ClientStart
import Theseus.Library.Mini.ClientTests
import Theseus.Library.Mini.CounterRules
import Theseus.Library.Mini.LocalRules
import Theseus.Library.Mini.PushRules
import Theseus.Library.Mini.RelocateRules
import Theseus.Library.Mini.ReserveRules
import Theseus.Library.RefArray.Client
import Theseus.Library.RefArray.ObjectStart
import Theseus.Library.Ring.MixedHistory
import Theseus.Library.Ring.Results
import Theseus.Library.Unique.Guard
import Theseus.Library.Mini.GrowRules
import Theseus.Library.Mini.TrackedMoveRules
import Theseus.Library.Mini.RelocateSyntax
import Theseus.Library.RefArray.Results
import Theseus.Library.Ring.LinkedAPI
import Theseus.Library.Ring.History
import Theseus.Library.Ring.WindowVerified
import Theseus.Library.Mini.GrowAttempt
import Theseus.Library.Mini.LocalDestroy
import Theseus.Library.PointerArray
import Theseus.Library.RefArray.Trace
import Theseus.Library.RefArray.Cleanup
import Theseus.Library.RefArray.Construction
import Theseus.Library.Ring.IteratorNamed
import Theseus.Library.Ring.IteratorSites
import Theseus.Library.Mini.CopyRollback
import Theseus.Library.Mini.GrowRestore
import Theseus.Library.Mini.AssignRules
import Theseus.Library.Mini.MoveRules
import Theseus.Library.Mini.GrowthRules
import Theseus.Library.Mini.Sharing
import Theseus.Library.RefArray.Links
import Theseus.Library.RefArray.Translation
import Theseus.Library.RefArray.Operands
import Theseus.Library.RefArray.Elements
import Theseus.Library.RefArray.Witness
import Theseus.Library.Ring.IteratorRules
import Theseus.Library.Mini.AppendRules
import Theseus.Library.Mini.DestroyRules
import Theseus.Library.Mini.GrowthAbort
import Theseus.Library.Ring.CallerSites
import Theseus.Library.Ring.Recovery
import Theseus.Library.Ring.Destruction
import Theseus.Library.Search.Results
import Theseus.Library.Mini.TrackedCreator
import Theseus.Library.Mini.RemoveRules
import Theseus.Library.Search.Implementation
import Theseus.Library.Ring.Constructor
import Theseus.Library.Mini.TrackedRule
import Theseus.Library.Mini.Creator
import Theseus.Library.Mini.NoGrowSteps
import Theseus.Library.Ring.Operations
import Theseus.Library.Ring.Client
import Theseus.Library.Search.CursorRules
import Theseus.Library.Search.Raw
import Theseus.Coalesce
import Theseus.Library.Mini.PlanRules
import Theseus.Library.Mini.Read
import Theseus.Library.Mini.Observers
import Theseus.Library.Search.Model
import Theseus.Library.Search.Lifetime
import Theseus.Library.Search.Translation
import Theseus.Library.Search.Operators
import Theseus.Library.Mini.Allocation
import Theseus.Library.Mini.PlanOwnership
import Theseus.Library.Mini.TrackedOwnership
import Theseus.Library.Search.Links
import Theseus.Library.Search.Witness
import Theseus.Library.Ring.PopExamples
import Theseus.Library.IntList.Results
import Theseus.Library.Ring.PushExamples
import Theseus.Library.Dynamic.PointerTable
import Theseus.Library.IntList.ClientPop
import Theseus.Library.Mini.Links
import Theseus.Library.Mini.Witness
import Theseus.Library.IntList.ClientStart
import Theseus.Library.Unique.UseAdopt
import Theseus.Library.IntList.Implementation
import Theseus.Library.IntList.Trace
import Theseus.Library.Ring.RotateRules
import Theseus.Library.Ring.ModelTests
import Theseus.Library.Unique.Results
import Theseus.Library.IntList.Reverse
import Theseus.Library.IntList.Accounting
import Theseus.Library.IntList.Construct
import Theseus.Library.IntList.NodeTransfer
import Theseus.Library.Ring.NormalizeRule
import Theseus.Library.Unique.Leave
import Theseus.Library.Unique.DestroyMethod
import Theseus.Library.Unique.Field
import Theseus.Library.Unique.Publish
import Theseus.Library.IntList.Pop
import Theseus.Library.IntList.Clear
import Theseus.Library.Ring.Removal
import Theseus.Library.Ring.IncrementRule
import Theseus.Library.Ring.ObserverSite
import Theseus.Library.Unique.MoveMethods
import Theseus.Library.Unique.Apply
import Theseus.Library.Unique.Links
import Theseus.Library.Unique.Witness
import Theseus.Library.IntList.Exchange
import Theseus.Library.IntList.Calls
import Theseus.Library.Ring.Witness
import Theseus.Library.Unique.Transfer
import Theseus.Library.Unique.Calls
import Theseus.Library.IntList.Links
import Theseus.Library.IntList.Witness
import Theseus.Library.Ring.Links
import Theseus.Library.Ring.Layout
import Theseus.Library.Dynamic.Results
import Theseus.Library.Dynamic.RollbackResults
import Theseus.Library.Dynamic.Rules
import Theseus.Library.Dynamic.Source
import Theseus.Library.Dynamic.Witness
import Theseus.Library.Dynamic.Bounds
import Theseus.Library.Dynamic.Delete
import Theseus.Library.Dynamic.Events
import Theseus.Library.Queue.Results
import Theseus.Library.Queue.History
import Theseus.Library.Queue.Methods
import Theseus.Library.Queue.ClientMethods
import Theseus.Library.Method
import Theseus.Library.Queue.Access
import Theseus.Library.Queue.Frame
import Theseus.Library.Queue.ClientArray
import Theseus.Library.Reverse.Results
import Theseus.Library.Reverse.ClientGenerated
import Theseus.Library.Reverse.Body
import Theseus.Library.Reverse.Contract
import Theseus.Library.Reverse.ClientArray
import Theseus.Library.Reverse.Instance
import Theseus.Library.Reverse.Steps
import Theseus.Library.Queue.Links
import Theseus.Library.QueueArithmetic
import Theseus.Library.Reverse.Program
import Theseus.Logic.ReferenceSteps
import Lean
import Theseus.Logic
import Theseus.Logic.CounterLink
import Theseus.Trial.Witness
import Theseus.Trial.Tariff.Witness
import Theseus.Trial.Dial.Witness
import Theseus.Logic.Many
import Theseus.Logic.Tutorial
import Theseus.Logic.RestoreResults
import Theseus.Logic.Results
import Theseus.Logic.SegmentSound

/-!
Dependency regression checks for the logic and its clients. Follow both
types and proof terms, including opaque definitions and constructor types.
Selecting declarations by module includes private helpers and reopened
namespaces. These checks detect dependencies on the listed implementations.
They cannot decide whether arbitrary Lean code implements a search.
-/
open Lean Theseus Theseus.Logic

private def dependencies (env : Environment) (roots : List Name) : CoreM NameSet := do
  let mut seen : NameSet := {}
  let mut todo := roots
  while let c :: more := todo do
    todo := more
    if seen.contains c then continue
    seen := seen.insert c
    let some info := env.checked.get.find? c | throwError "unknown declaration {c}"
    todo := info.type.getUsedConstants.toList ++ todo
    if let some value := info.value? (allowOpaque := true) then
      todo := value.getUsedConstants.toList ++ todo
    if let .inductInfo ind := info then todo := ind.ctors ++ todo
  return seen

/-- Test all prefixes of a declaration, including the full name. -/
private def blockedBy (banned : NameSet) : Name → Bool
  | .anonymous => banned.contains .anonymous
  | n@(.str p _) | n@(.num p _) => banned.contains n || blockedBy banned p

private def audit (label : String) (roots banned required : List Name)
    (isolated : NameSet := {}) : CoreM Unit := do
  if roots.isEmpty then throwError "{label} has no declarations to check"
  let env ← getEnv
  let used ← dependencies env roots
  -- A blocked module can contribute thousands of declaration prefixes.
  let blocked := NameSet.ofList banned
  for c in used do
    if let some (.axiomInfo _) := env.checked.get.find? c then
      unless [``propext,``Classical.choice,``Quot.sound].contains c do
        throwError "{label} depends on unexpected axiom {c}"
    if isolated.contains c || blockedBy blocked c then
      throwError "{label} depends on {c}"
  for c in required do
    unless used.contains c do throwError "{label} no longer uses {c}"

/-- Check the imported modules too. An unused implementation proof would
escape a test following just the proof terms. -/
private def importBarrier (roots forbidden : List Name) : CoreM Unit := do
  let header := (← getEnv).header
  let mut imports : Std.HashMap Name (Array Import) := {}
  for mod in header.moduleNames, data in header.moduleData do
    imports := imports.insert mod data.imports
  let mut seen : NameSet := {}
  let mut todo := roots
  while let mod :: rest := todo do
    todo := rest
    if seen.contains mod then continue
    seen := seen.insert mod
    if forbidden.contains mod then
      throwError "abstract clients {roots} import implementation or witness module {mod}"
    let some direct := imports[mod]? | throwError "missing module {mod}"
    for imp in direct do
      todo := imp.module :: todo

/-- A public tactic elaborates implicit program syntax and memory
arguments. Check that the generated client proof uses a public rule.
Direct Step inversion and private instruction rules belong in that rule.
Source text checks in scripts/audit.py complement this test. -/
private def clientBoundary (clients : List Name) : CoreM Unit := do
  let header := (← getEnv).header
  let machine := [``Step, ``CoreLife.mem_outgoing, ``CoreLife.outgoing, ``Segment, ``To,
    ``wp_next, ``wp_end, ``wp_walk, ``closed_post, ``Triple.lift, ``Action.lift]
  for mod in header.moduleNames, data in header.moduleData do
    if !clients.contains mod then continue
    for c in data.constants do
      let mut direct := c.type.getUsedConstants
      if let some val := c.value? (allowOpaque := true) then
        direct := direct ++ val.getUsedConstants
      for dep in direct do
        if machine.any (·.isPrefixOf dep) then
          throwError "client {c.name} directly uses {dep}"

/-- Coverage follows source modules even for declarations placed in an
unrelated namespace. Traverse subdirectories too, so adding another client
or internal implementation requires including its import in this test. -/
private def checkCoverage (mods : Array Name) : CoreM Unit := do
  let mut todo : List (System.FilePath × Name) :=
    [("Theseus/Applications", `Theseus.Applications), ("Theseus/Framework", `Theseus.Framework),
     ("Theseus/Logic", `Theseus.Logic), ("Theseus/Trial", `Theseus.Trial),
     ("Theseus/Library", `Theseus.Library)]
  while let (dir, parent) :: more := todo do
    todo := more
    if !(← dir.isDir) then continue
    for file in ← dir.readDir do
      if ← file.path.isDir then
        todo := (file.path, Name.str parent file.fileName) :: todo
      else if file.path.extension == some "lean" then
        let mod := Name.str parent (file.path.fileStem.getD "")
        unless mods.contains mod do
          throwError "logic module {mod} missing from dependency audit"

-- The support list of each new module is the exact transitive set of
-- Library imports. All applications, trial files and logic examples remain
-- inaccessible. Modules with no Library dependency retain the default rule.
private def reviewedScopes : List (List Name × List Name) :=
  [([`Theseus.Framework.LifetimeGrowth],
    [`Theseus.Library.Added,`Theseus.Library.Dynamic.Storage,`Theseus.Library.Method,
     `Theseus.Library.MethodExit,`Theseus.Library.Reclaim,`Theseus.Library.ReclaimFrame]),
   ([`Theseus.Framework.MixedTable],
    [`Theseus.Library.Catch,`Theseus.Library.Dynamic.Array,`Theseus.Library.Dynamic.Bounds,
     `Theseus.Library.Dynamic.Delete,`Theseus.Library.Dynamic.New,
     `Theseus.Library.Dynamic.Ownership,`Theseus.Library.Dynamic.Rollback,
     `Theseus.Library.Dynamic.Rules,`Theseus.Library.Dynamic.Storage,
     `Theseus.Library.Queue.ClientArray,`Theseus.Library.Reverse.ClientArray,
     `Theseus.Library.ScalarExit]),
   ([`Theseus.Framework.Intervals,`Theseus.Framework.InvokeDiagnose,
     `Theseus.Framework.RecursiveView,`Theseus.Framework.Refinement,
     `Theseus.Framework.Structural],
    [`Theseus.Library.Catch,`Theseus.Library.Dynamic.Array,`Theseus.Library.Dynamic.Bounds,
     `Theseus.Library.Dynamic.Delete,`Theseus.Library.Dynamic.New,
     `Theseus.Library.Dynamic.Ownership,`Theseus.Library.Dynamic.Rollback,
     `Theseus.Library.Dynamic.Rules,`Theseus.Library.Dynamic.Storage,
     `Theseus.Library.Reverse.ClientArray]),
   ([`Theseus.Framework.ProtocolCharge,`Theseus.Framework.ProtocolLoan,
     `Theseus.Framework.ProtocolSafety,`Theseus.Framework.ProtocolSchedule,
     `Theseus.Framework.ProtocolStep,`Theseus.Framework.ProtocolTotals],
    [`Theseus.Library.Concurrent.Adequacy,`Theseus.Library.Concurrent.Boundary,
     `Theseus.Library.Concurrent.Contract,`Theseus.Library.Concurrent.Invariant,
     `Theseus.Library.Concurrent.Lock,`Theseus.Library.Concurrent.Machine,
     `Theseus.Library.Concurrent.MachineRace,`Theseus.Library.Concurrent.Preservation,
     `Theseus.Library.Concurrent.Progress,`Theseus.Library.Concurrent.Protocol,
     `Theseus.Library.Concurrent.Race,`Theseus.Library.Concurrent.RaceHB,
     `Theseus.Library.Concurrent.WP]),
   ([`Theseus.Framework.ProtocolCounters,`Theseus.Framework.ProtocolIdentity,
     `Theseus.Framework.ProtocolReplay,`Theseus.Framework.ProtocolReturns],
    [`Theseus.Library.Concurrent.Contract,`Theseus.Library.Concurrent.Machine,
     `Theseus.Library.Concurrent.Protocol,`Theseus.Library.Concurrent.Race]),
   ([`Theseus.Framework.TransportBody,`Theseus.Framework.TransportMemory,
     `Theseus.Framework.TransportRegion],
    [`Theseus.Library.Direct,`Theseus.Library.DirectDestroy,`Theseus.Library.Dynamic.Storage,
     `Theseus.Library.Method,`Theseus.Library.OneField]),
   ([`Theseus.Framework.Assembly,`Theseus.Framework.Shift,`Theseus.Framework.ShiftInverse,
     `Theseus.Framework.ShiftLink,`Theseus.Framework.Transport],
    [`Theseus.Library.Direct,`Theseus.Library.DirectDestroy,`Theseus.Library.Method,
     `Theseus.Library.OneField]),
   ([`Theseus.Framework.Invoke,`Theseus.Framework.InvokeClient,
     `Theseus.Framework.InvokeInstall],
    [`Theseus.Library.Direct,`Theseus.Library.Dynamic.Delete,`Theseus.Library.Dynamic.Storage,
     `Theseus.Library.Execution,`Theseus.Library.Method,`Theseus.Library.PointerLocal,
     `Theseus.Library.Reverse.ClientArray,`Theseus.Library.StableLocal]),
   ([`Theseus.Framework.InvokeCell],
    [`Theseus.Library.Direct,`Theseus.Library.Dynamic.Delete,`Theseus.Library.Dynamic.Storage,
     `Theseus.Library.Method,`Theseus.Library.PointerLocal,`Theseus.Library.StableLocal]),
   ([`Theseus.Framework.AlgorithmBranch,`Theseus.Framework.AlgorithmFrame,
     `Theseus.Framework.AlgorithmInvocation,`Theseus.Framework.AlgorithmTemplate,
     `Theseus.Framework.AlgorithmTraversal],
    [`Theseus.Library.Direct,`Theseus.Library.Dynamic.Storage,`Theseus.Library.LocalRetire,
     `Theseus.Library.Method,`Theseus.Library.Padding,`Theseus.Library.Reverse.Expressions,
     `Theseus.Library.Reverse.Invariant,`Theseus.Library.Reverse.Local,
     `Theseus.Library.Reverse.Memory,`Theseus.Library.Reverse.Syntax,
     `Theseus.Library.Search.Cost,`Theseus.Library.Search.Model,
     `Theseus.Library.Search.Public]),
   ([`Theseus.Framework.InvokeStore],
    [`Theseus.Library.Direct,`Theseus.Library.Method]),
   ([`Theseus.Framework.AlgorithmOperators,`Theseus.Framework.AlgorithmRange],
    [`Theseus.Library.Direct,`Theseus.Library.Method,`Theseus.Library.Padding,
     `Theseus.Library.Search.Cost,`Theseus.Library.Search.Model,
     `Theseus.Library.Search.Public]),
   ([`Theseus.Framework.SpecCheck,`Theseus.Framework.SpecCheckBranch,
     `Theseus.Framework.SpecCheckMode],
    [`Theseus.Library.Dynamic.Events]),
   ([`Theseus.Framework.FiniteWitness],
    [`Theseus.Library.Execution]),
   ([`Theseus.Framework.Dependencies,`Theseus.Framework.DispatchMode,
     `Theseus.Framework.Invariant,`Theseus.Framework.InvariantProof,
     `Theseus.Framework.InvariantReplay,`Theseus.Framework.JointAgreement,
     `Theseus.Framework.JointLoop,`Theseus.Framework.Normalize,
     `Theseus.Framework.NormalizeMeasure,`Theseus.Framework.Physical,
     `Theseus.Framework.PhysicalWalk,`Theseus.Framework.Recurrence,
     `Theseus.Framework.SeparateLoop],
    [`Theseus.Library.Method,`Theseus.Library.Padding]),
   ([`Theseus.Framework.Wrapped],
    [`Theseus.Library.Queue.Access,`Theseus.Library.Queue.Automatic,
     `Theseus.Library.Queue.Contract,`Theseus.Library.Queue.Layout,
     `Theseus.Library.Queue.Library,`Theseus.Library.Queue.Public,
     `Theseus.Library.Queue.Representation,`Theseus.Library.Queue.Syntax,
     `Theseus.Library.QueueAPI,`Theseus.Library.QueueModel]),
   ([`Theseus.Framework.InvokePlan],
    [`Theseus.Library.Reverse.ClientArray]),
   ([`Theseus.Framework.AlgorithmCount],
    [`Theseus.Library.Search.Cost,`Theseus.Library.Search.Model,`Theseus.Library.Search.Public])]

private def reviewedImports (examples : List Name) : CoreM (List Name) := do
  let header := (← getEnv).header
  let mut imports : Std.HashMap Name (Array Import) := {}
  for mod in header.moduleNames, data in header.moduleData do
    imports := imports.insert mod data.imports
  let mut checked := []
  for (roots, support) in reviewedScopes do
    for root in roots do
      if checked.contains root then throwError "duplicate import scope for {root}"
      let mut todo := [root]
      let mut seen : NameSet := {}
      while let mod :: rest := todo do
        todo := rest
        if seen.contains mod then continue
        if (`Theseus.Applications).isPrefixOf mod || (`Theseus.Trial).isPrefixOf mod ||
            examples.contains mod || ((`Theseus.Library).isPrefixOf mod && !support.contains mod) then
          throwError "{root} imports forbidden support {mod}"
        seen := seen.insert mod
        let some direct := imports[mod]? | throwError "missing module {mod}"
        for imp in direct do
          todo := imp.module :: todo
      for mod in support do
        unless seen.contains mod do throwError "unused allowance {mod} at {root}"
      checked := root :: checked
  return checked

-- These seven correspondence results expose the exact target step count
-- or project safety from that simulation. Keep the execution ban on all
-- other declarations, including private helpers in the same modules.
private def simulationClaims : List Name :=
  [``Framework.Lower.Prefix.simulate, ``Framework.Lower.Prefix.universal,
   ``Framework.Lower.Prefix.safe, ``Framework.Lower.Prefix.partialPost,
   ``Framework.Lower.Certificate.simulate, ``Framework.Lower.Certificate.safe,
   ``Framework.Lower.Certificate.partialPost]

-- A concrete execution can refute a universal claim. Keep all its helpers
-- out of positive proofs, and check the execution evidence separately.
private def concreteClients : List Name :=
  [`Theseus.Framework.CallRefutation, `Theseus.Framework.CallObservation,
   `Theseus.Framework.DiscoverConcrete, `Theseus.Framework.Playback]

private def modules : CoreM (List Name × NameSet) := do
  let header := (← getEnv).header
  checkCoverage header.moduleNames
  let separate := [
    `Theseus.Applications.Mixed.Witness,
    `Theseus.Applications.ConversionWitness,
    `Theseus.Applications.StopWitness,`Theseus.Applications.StopExact,
    `Theseus.Applications.AbortWitness,`Theseus.Applications.AbortExact,
    `Theseus.Applications.SeriesWitness,`Theseus.Applications.SeriesResults,
    `Theseus.Applications.ReusingResult,
    `Theseus.Applications.BranchWitness,`Theseus.Applications.RecoverWitness,`Theseus.Applications.RestoreExact,
    `Theseus.Applications.ChainCallerWitness,`Theseus.Applications.ChainCallerExact,
    `Theseus.Applications.CircularResults,
    `Theseus.Applications.SeekWitness,`Theseus.Applications.SeekResults,
    `Theseus.Applications.RemitWitness,`Theseus.Applications.RemitExact,
    `Theseus.Applications.OwnerWitness,`Theseus.Applications.OwnerExact,
    `Theseus.Applications.ChainResult,
    `Theseus.Applications.QueueCallerResults,
    `Theseus.Applications.QueueResults,
    `Theseus.Applications.ReverseCallerResult,
    `Theseus.Applications.ScopedWitness,`Theseus.Applications.CellWitness,`Theseus.Applications.ScopedResults,
    `Theseus.Applications.ReverseResults,
    `Theseus.Applications.DirectResults, `Theseus.Applications.ClientResults, `Theseus.Applications.SignedWitness,
    `Theseus.Library.Mini.HistoryWitness,`Theseus.Library.Mini.HistoryResults,
    `Theseus.Library.Mini.Results,`Theseus.Library.Dynamic.InventoryWitness,
    `Theseus.Library.Tutorial.Witness,`Theseus.Library.Tutorial.Results,
    `Theseus.Library.Concurrent.CellWitness,`Theseus.Library.Concurrent.CellResults,
    `Theseus.Library.Concurrent.Scheduler,`Theseus.Library.Concurrent.ScheduleWorkers,
    `Theseus.Library.Concurrent.FifoRun,`Theseus.Library.Concurrent.FifoWitness,
    `Theseus.Library.Concurrent.FifoWitnessControl,`Theseus.Library.Concurrent.FifoResults,
    `Theseus.Library.Ring.Results,`Theseus.Library.RefArray.Results,`Theseus.Library.RefArray.Witness,`Theseus.Library.Search.Results,`Theseus.Library.Mini.Witness,`Theseus.Library.Search.Witness,
    `Theseus.Library.Unique.Results,`Theseus.Library.Ring.ObserverSite,
    `Theseus.Library.Unique.Witness,`Theseus.Library.Unique.EventWitness,`Theseus.Library.Ring.Witness,
    `Theseus.Library.IntList.Witness,`Theseus.Library.IntList.Results,
    `Theseus.Library.Ring.Reached,`Theseus.Library.Ring.PushExamples,`Theseus.Library.Ring.PopExamples,
    `Theseus.Library.Dynamic.Results,`Theseus.Library.Dynamic.Witness,
    `Theseus.Library.Dynamic.RollbackWitness,`Theseus.Library.Dynamic.RollbackResults,
    `Theseus.Library.Dynamic.EventWitness,
    `Theseus.Library.Execution,`Theseus.Library.Queue.Results,
    `Theseus.Library.Queue.Witness,`Theseus.Library.Reverse.Results, `Theseus.Library.Reverse.Witness,
    `Theseus.Logic.Witnesses, `Theseus.Logic.Results,
    `Theseus.Logic.RestoreResults, `Theseus.Trial.Witness,`Theseus.Trial.Tariff.Witness,
    `Theseus.Trial.Dial.Witness]
  let mut universal := []
  let mut isolated : NameSet := {}
  for mod in header.moduleNames, data in header.moduleData do
    if !(`Theseus.Logic).isPrefixOf mod && !(`Theseus.Trial).isPrefixOf mod &&
        !(`Theseus.Library).isPrefixOf mod && !(`Theseus.Framework).isPrefixOf mod &&
        !(`Theseus.Applications).isPrefixOf mod && mod != `Theseus.Declarations &&
        mod != `Theseus.Header then continue
    for c in data.constants do
      if separate.contains mod then
        isolated := isolated.insert c.name
      else
        -- Traversing the constructors of Policy necessarily discovers
        -- fixed. Reject its actual use in these declarations instead.
        let fixed := fun (e : Lean.Expr) => e.getUsedConstants.contains ``Policy.fixed
        if fixed c.type || (c.value? (allowOpaque := true)).any fixed then
          throwError "{c.name} directly selects the fixed policy"
        if concreteClients.contains mod then
          isolated := isolated.insert c.name
        else unless simulationClaims.contains c.name do
          universal := c.name :: universal
  return (universal, isolated)

/-- Require independent proofs for each new translation unit. In
particular, its caller uses the published specification. Only linking
may use the implementation, and only the reverse implication of the
result theorem needs a closed reduction. -/
private def auditTrial (ns rep pack : Name) (excluded executions : List Name)
    (isolated : NameSet) (operations : List Name := [``Source.Reads.mul])
    (callerSteps : List Name := []) : CoreM Unit := do
  let decl := Name.str ns
  let spec := decl "Spec"
  let body := decl "implementation"
  let caller := decl "caller"
  let witness := decl "witness"
  let localOnly := excluded ++ executions ++ [``initial,``VerifiedMain,``adequacy]
  audit s!"{ns} contract" [spec,rep] localOnly
    [``RefSpec,``refPost,``point] isolated
  audit s!"{ns} body" [body] localOnly
    ([spec,decl "program",``RefSpec.prove,``Source.Body.branch,
      ``Source.Updates.assign,``Source.Body.ret] ++ operations) isolated
  audit s!"{ns} caller" [caller] (body :: excluded)
    ([spec,pack,``Source.Main.callFrame,``Triple.frame,``agreement,``Source.Kept.localInt,
      ``Source.init_world,``Source.Resume.finish,``Source.Reads.kept] ++ callerSteps) isolated
  audit s!"{ns} link" [decl "only"] excluded
    [decl "verified",body,caller,``Linked.close,``adequacy] isolated
  audit s!"{ns} witness" [witness] (excluded ++ [``VerifiedMain,``adequacy,``Triple,``Segment,
    ``Theseus.explore,``Theseus.traverse]) [decl "program",``initial_sound,``Theseus.run]
  audit s!"{ns} result" [decl "exact_result"] excluded
    [decl "only",witness,``adequacy,``initial_sound]

private def checkCircular (bounded executions : List Name) (isolated : NameSet) : CoreM Unit := do
  let header := (← getEnv).header
  let support := [`Theseus.Library.Reverse.ClientArray,`Theseus.Library.Queue.ClientArray,
    `Theseus.Library.Dynamic.Storage,`Theseus.Library.ScalarExit,
    `Theseus.Library.Ring.Public,`Theseus.Library.Ring.Contract,
    `Theseus.Library.Ring.Automatic,`Theseus.Library.Ring.Lifetime,
    `Theseus.Library.Ring.Provision,
    `Theseus.Library.Ring.RecoveryContract,`Theseus.Library.Ring.IteratorContract,
    `Theseus.Library.Ring.Ends,`Theseus.Library.Ring.IteratorResult,
    `Theseus.Library.Ring.IteratorLifetime,`Theseus.Library.Ring.Dispatch,
    `Theseus.Library.Ring.IteratorCreation,`Theseus.Library.Ring.API,
    `Theseus.Applications.CircularBase,`Theseus.Applications.CircularFrame,
    `Theseus.Applications.CircularExit,`Theseus.Applications.CircularFocus,
    `Theseus.Applications.CircularStart,`Theseus.Applications.CircularRead,
    `Theseus.Library.ScalarTemporary,`Theseus.Applications.CircularTemporary,
    `Theseus.Library.ReservedInt,`Theseus.Applications.CircularSave,
    `Theseus.Applications.CircularReturn,`Theseus.Applications.CircularCounter,
    `Theseus.Applications.CircularIndex,`Theseus.Applications.CircularInsert,
    `Theseus.Applications.CircularFill,`Theseus.Library.Ring.IteratorSyntax,
    `Theseus.Library.Method,`Theseus.Library.Padding,
    `Theseus.Library.Ring.IteratorLeave,`Theseus.Library.Ring.IteratorDispatch,
    `Theseus.Library.Ring.IteratorDereference,`Theseus.Applications.CircularProduct,
    `Theseus.Applications.CircularAccumulate,`Theseus.Applications.CircularTraverse,
    `Theseus.Applications.CircularClose,`Theseus.Applications.CircularFold,
    `Theseus.Applications.CircularRegisters,`Theseus.Applications.CircularLoops,
    `Theseus.Applications.CircularMode]
  let source := [`Theseus.Library.Ring.Window,`Theseus.Library.Ring.Weighted]
  let clients := [`Theseus.Applications.CircularWindow,`Theseus.Applications.CircularWeighted]
  let privateModules := header.moduleNames.toList.filter fun m =>
    [`Theseus.Library,`Theseus.Trial,`Theseus.Applications].any (·.isPrefixOf m) &&
      !(support ++ source ++ clients).contains m
  importBarrier [`Theseus.Applications.CircularMode] (privateModules ++ clients ++ source)
  importBarrier clients privateModules
  importBarrier [`Theseus.Applications.CircularWindow]
    [`Theseus.Applications.CircularWeighted,`Theseus.Library.Ring.Weighted]
  importBarrier [`Theseus.Applications.CircularWeighted]
    [`Theseus.Applications.CircularWindow,`Theseus.Library.Ring.Window]
  clientBoundary clients
  let legacy := [`Theseus.Library.Ring.Client,`Theseus.Library.Ring.Caller,
    `Theseus.Library.Ring.WeightedProof,`Theseus.Library.Ring.WindowProof,
    `Theseus.Library.Ring.ClientRules,`Theseus.Library.Ring.WeightedLoop,
    `Theseus.Library.Ring.ClientStart,`Theseus.Library.Ring.ClientEval,
    `Theseus.Library.Ring.IteratorClient,`Theseus.Library.Ring.IteratorGuard,
    `Theseus.Library.Ring.WeightedVerified,`Theseus.Library.Ring.WindowVerified,
    `Theseus.Library.Ring.Implementation,`Theseus.Library.Ring.Results]
  importBarrier [`Theseus.Applications.CircularLink] (`Theseus.Library.Ring.Witness :: legacy)
  importBarrier [`Theseus.Applications.CircularResults] legacy
  -- Keep the launch type comparison separate. The original Entry
  -- schemas come from the earlier syntax modules, never their proofs.
  let previous := [`Theseus.Library.Ring.Client,`Theseus.Library.Ring.WeightedProof,
    `Theseus.Library.Ring.WindowProof,`Theseus.Library.Ring.WeightedVerified,
    `Theseus.Library.Ring.WindowVerified,`Theseus.Library.Ring.Results,
    `Theseus.Library.Ring.Witness,`Theseus.Applications.CircularLink]
  let matched := [`Theseus.Applications.CircularOriginalWindow,
    `Theseus.Applications.CircularOriginalWeighted]
  importBarrier matched (previous ++ source ++ clients ++ [`Theseus.Library.Ring.Implementation,
    `Theseus.Library.Ring.Library,`Theseus.Library.Ring.Links])
  importBarrier [`Theseus.Applications.CircularOriginalLink] previous
  clientBoundary matched
  let excluded := bounded ++ executions ++ [``adequacy,``Library.Ring.Client.callerWindow,
    ``Library.Ring.Client.callerWeighted,``Library.Ring.Client.verifyWindow,
    ``Library.Ring.Client.verifyWeighted]
  for (caller,link,site) in [
    (``Applications.Circular.originalWindow,``Applications.Circular.compareWindow,``Library.Ring.Client.entryWindowBody),
    (``Applications.Circular.originalWeighted,``Applications.Circular.compareWeighted,``Library.Ring.Client.entryWeightedBody)] do
    audit s!"Open span compatibility {caller}" [caller] (``Library.Ring.implementation :: excluded)
      [``Library.Ring.Client.Provided,``Applications.Circular.start,``VerifiedMain] isolated
    audit s!"Compatible span implementation {link}" [link] excluded
      [caller,site,``Library.Ring.implementation,``Linked.link] isolated
  let mut blocked := bounded ++ executions ++ [``Library.Ring.api,``Library.Ring.concrete,
    ``Library.Ring.attached,``Library.Ring.library,``Library.Ring.recover,``adequacy]
  for mod in header.moduleNames, data in header.moduleData do
    if legacy.contains mod then
      blocked := data.constants.foldl (fun acc c => c.name :: acc) blocked
  let common := [``Applications.Circular.start,``Applications.Circular.arguments,
    ``Applications.Circular.destroy,``Applications.Circular.sweep,
    ``Framework.Buffer.Caller.cleanup,``Indexed.retire_array,
    ``Library.Ring.API,``Library.Ring.Recover,``Library.Ring.Client.loadLoan,``VerifiedMain,``Step]
  let window := [``Framework.Dialogue.Run.branch,``Framework.Dialogue.Run.statement,
    ``Framework.Dialogue.Read.disjoin,``Framework.Dialogue.Read.unequal,``Applications.Circular.ask,
    ``Applications.Circular.materialize,``Applications.Circular.takeFirst,``Applications.Circular.inspectEnd,
    ``Applications.Circular.save,``Applications.Circular.savedReturn,``Library.Ring.Client.remove,
    ``Library.Ring.Client.read,``Library.Ring.window]
  let weighted := [``Applications.Circular.Loops.rangeLoop,``Applications.Circular.Loops.iteration,
    ``Applications.Circular.Loops.declare,``Applications.Circular.Loops.visit,
    ``Applications.Circular.Loops.visitAll,``Applications.Circular.Loops.product,
    ``Applications.Circular.Loops.registerReturn,``Library.Ring.Client.append,
    ``Library.Ring.Client.compareEnd,``Library.Ring.Client.readAt,``Library.Ring.Client.moveNext,
    ``Library.Ring.weighted]
  audit "Span observer and overwrite" [``Applications.Circular.callerWindow]
    (``Library.Ring.weighted :: blocked) (common ++ window) isolated
  audit "Span traversal and lvalue pushes" [``Applications.Circular.callerWeighted]
    (``Library.Ring.window :: blocked) (common ++ weighted) isolated
  for (caller,linked,sourceLink,result,witness) in [
      (``Applications.Circular.callerWindow,``Applications.Circular.automaticWindow,``Library.Ring.linkWindow,
        ``Applications.Circular.windowExact,``Library.Ring.witnessWindow),
      (``Applications.Circular.callerWeighted,``Applications.Circular.automaticWeighted,``Library.Ring.linkWeighted,
        ``Applications.Circular.weightedExact,``Library.Ring.witnessWeighted)] do
    audit s!"Header resolution for {caller}" [linked] (bounded ++ executions ++ [``adequacy])
      [``Library.Ring.api,``Library.Ring.recover,caller,sourceLink,``Header.Linked] isolated
    audit s!"Exact span result {result}" [result] [``Theseus.explore]
      [linked,witness,``VerifiedMain.only,``adequacy,``initial_sound]

private def checkQueue (bounded executions : List Name) (isolated : NameSet) : CoreM Unit := do
  let header := (← getEnv).header
  let qBodies := [`Theseus.Applications.QueueAPI,`Theseus.Applications.QueueActions,
    `Theseus.Applications.QueueLayout,`Theseus.Applications.QueueReclaim,`Theseus.Applications.QueueBuild,
    `Theseus.Applications.QueueTransitions,`Theseus.Applications.QueueEnd]
  let qClients := header.moduleNames.toList.filter fun m =>
    m.toString.startsWith "Theseus.Library.Queue.Client"
  let qPrograms := [`Theseus.Library.Queue.A,`Theseus.Library.Queue.B,`Theseus.Library.Queue.Links,
    `Theseus.Library.Concurrent.Program,`Theseus.Library.Concurrent.FifoLink,`Theseus.Library.Concurrent.FifoClient]
  let qOld := [`Theseus.Library.Queue.Methods,`Theseus.Library.Queue.Expressions,
    `Theseus.Library.Queue.Calls,`Theseus.Library.Queue.Borrow,`Theseus.Library.Queue.Constructor,
    `Theseus.Library.Queue.Fields,`Theseus.Library.Queue.Launch,`Theseus.Library.Queue.Destruction,
    `Theseus.Library.Queue.Implementation,`Theseus.Library.Queue.Link,`Theseus.Library.Queue.Results,
    `Theseus.Library.Concurrent.FifoVerified,`Theseus.Library.Concurrent.FifoResults]
  let qLinks := [`Theseus.Applications.QueueLink,`Theseus.Applications.QueueParallel]
  let qWitnesses := [`Theseus.Library.Queue.Witness,`Theseus.Library.Concurrent.FifoWitness]
  importBarrier qBodies (qOld ++ qClients ++ qPrograms ++ qLinks ++ qWitnesses)
  importBarrier qLinks (qOld ++ qWitnesses)
  importBarrier [`Theseus.Applications.QueueResults] qOld
  clientBoundary qBodies
  let mut noOldQueue := bounded
  for mod in header.moduleNames, data in header.moduleData do
    if qOld.contains mod then
      noOldQueue := data.constants.foldl (fun seen c => c.name :: seen) noOldQueue
  let qSchema := [`Theseus.Library.Queue.Source.record,`Theseus.Library.Queue.Source.data,
    `Theseus.Library.Queue.Source.capacity,`Theseus.Library.Queue.Source.head,`Theseus.Library.Queue.Source.count]
  let mut noQueueScript := noOldQueue ++ executions
  for mod in header.moduleNames, data in header.moduleData do
    if mod == `Theseus.Library.Queue.Syntax then
      for c in data.constants do
        unless qSchema.contains c.name do
          noQueueScript := c.name :: noQueueScript
  for mod in header.moduleNames, data in header.moduleData do
    if qBodies.contains mod then
      audit s!"Independent FIFO helpers {mod}" (data.constants.toList.map (·.name)) noQueueScript [] isolated
  let qRules := [``Framework.Model.verify,``Framework.MethodRun.check,``Framework.Guarded.invoke,
    ``Framework.Obligation.finish,``Framework.Located.read,``Framework.Definition.link]
  audit "Certified FIFO push" [``Applications.Bounded.push] noQueueScript
    (qRules ++ [``Framework.Guarded.allow,``Framework.Guarded.early,``Framework.methodStore,
      ``Framework.Located.increase,``Library.Queue.push_update,``Framework.Obligation.inspect]) isolated
  audit "Certified FIFO pop" [``Applications.Bounded.pop] noQueueScript
    (qRules ++ [``Framework.Guarded.allow,``Framework.Guarded.early,``Framework.methodElement,
      ``Framework.Located.decrease,``Framework.Located.assign,``Framework.methodStore,
      ``Library.Queue.pop_update,``Framework.Obligation.inspect]) isolated
  audit "Certified FIFO size" [``Applications.Bounded.size] noQueueScript qRules isolated
  audit "Certified FIFO construction" [``Applications.Bounded.construct] noQueueScript
    [``Framework.RecordPair.execute,``Framework.RecordPair.member,``Framework.RecordPair.release,
     ``Framework.Definition.link,``Library.Initializer.two,``Library.Queue.recordTickets.issue] isolated
  audit "Certified FIFO teardown" [``Applications.Bounded.destroy] noQueueScript
    [``Framework.ScalarRecord.certify,``Framework.ScalarRecord.destroy,``Memory.finishDestruction,``Library.Queue.recordTickets.retire] isolated
  audit "FIFO implementation" [``Applications.Bounded.implementation] noQueueScript
    [``Applications.Bounded.certified,``Applications.Bounded.construct,``Applications.Bounded.destroy,
     ``Applications.Bounded.push,``Applications.Bounded.pop,``Applications.Bounded.size] isolated
  for (client,safe,exactResult,witness) in [
      (``Library.Queue.ClientA.caller,``Applications.Bounded.safeA,``Applications.Bounded.exactA,``Library.Queue.witnessA),
      (``Library.Queue.ClientB.caller,``Applications.Bounded.safeB,``Applications.Bounded.exactB,``Library.Queue.witnessB)] do
    audit s!"FIFO safety {safe}" [safe] noOldQueue
      [client,``Applications.Bounded.implementation,``adequacy] isolated
    audit s!"FIFO result {exactResult}" [exactResult] (noOldQueue.filter (!bounded.contains ·))
      [client,``Applications.Bounded.implementation,``VerifiedMain.only,witness]
  audit "FIFO parallel safety" [``Applications.Bounded.safety,``Applications.Bounded.linearizable,
    ``Applications.Bounded.clean] noOldQueue
    [``Applications.Bounded.certified,``Library.Concurrent.FIFO.verify,
     ``Library.Concurrent.FIFO.refinement,``Library.Concurrent.FIFO.teardown] isolated
  audit "FIFO parallel result" [``Applications.Bounded.exactParallel] (noOldQueue.filter (!bounded.contains ·))
    [``Applications.Bounded.clean,``Library.Concurrent.FIFO.Witness.zero,``Library.Concurrent.FIFO.Witness.one]
  let qUse := [`Theseus.Applications.QueuePublic,`Theseus.Applications.QueueCallerA,
    `Theseus.Applications.QueueCallerB]
  let qPrior := qOld ++ qLinks ++ qWitnesses ++ (qClients.erase `Theseus.Library.Queue.ClientArray)
  let qPrivate := qBodies ++ [`Theseus.Library.Queue.Library,`Theseus.Library.Queue.Syntax,
    `Theseus.Library.Queue.Layout,`Theseus.Library.Queue.Representation,`Theseus.Library.Queue.Links,
    `Theseus.Applications.QueueCallerLink,`Theseus.Applications.QueueCallerResults]
  importBarrier qUse (qPrior ++ qPrivate)
  importBarrier [`Theseus.Applications.QueueCallerA] [`Theseus.Library.Queue.B,`Theseus.Applications.QueueCallerB]
  importBarrier [`Theseus.Applications.QueueCallerB] [`Theseus.Library.Queue.A,`Theseus.Applications.QueueCallerA]
  importBarrier [`Theseus.Applications.QueuePublic] [`Theseus.Library.Queue.A,`Theseus.Library.Queue.B]
  importBarrier [`Theseus.Applications.QueueCallerLink] qPrior
  importBarrier [`Theseus.Applications.QueueCallerResults] (qOld ++ qLinks)
  clientBoundary qUse
  let qNoClient := [`Theseus.Library.Queue.Client,`Theseus.Library.Queue.ClientA,
    `Theseus.Library.Queue.ClientB,``Applications.Bounded.verifiedA,``Applications.Bounded.verifiedB]
  let qCallRules := [``Framework.Borrowed.verify,``Framework.Borrowed.contractOf,
    ``Applications.Bounded.expose,``Framework.Borrowed.Plan.array,``Framework.Borrowed.Plan.scalar,
    ``Framework.Borrowed.Plan.construct,``Framework.Borrowed.Plan.guard,``Framework.Borrowed.Plan.returnValue,
    ``Framework.Borrowed.Effect.ofRead,``Framework.Borrowed.Effect.output,``Framework.Borrowed.Effect.pass,``Framework.Borrowed.Return.prove,
    ``Framework.Borrowed.Finish.object,``Framework.Borrowed.Finish.last,``Framework.Borrowed.Sweep.data,
    ``Indexed.retire_array,``Indexed.Method.unary,``Indexed.wp_call2]
  let qBlocked := noQueueScript ++ qNoClient ++ [``Library.Queue.concrete,``Library.Queue.library,
    ``Applications.Bounded.implementation,``Applications.Bounded.certified]
  for (caller,verified,result,extra,witness) in [
      (``Applications.Bounded.callerA,``Applications.Bounded.automaticA,``Applications.Bounded.answerA,
        [``Framework.Borrowed.Effect.equal,``Framework.Borrowed.Effect.observe,``Indexed.Method.nullary],
        ``Library.Queue.witnessA),
      (``Applications.Bounded.callerB,``Applications.Bounded.automaticB,``Applications.Bounded.answerB,
        [``Framework.Borrowed.Effect.read,``Framework.Borrowed.Finish.data],``Library.Queue.witnessB)] do
    audit s!"Automatic public FIFO client {caller}" [caller] qBlocked (qCallRules ++ extra) isolated
    audit s!"New FIFO provider and client {verified}" [verified] (qNoClient ++ noOldQueue)
      [``Applications.Bounded.implementation,caller,``Header.Linked] isolated
    audit s!"FIFO answer {result}" [result] (qNoClient ++ (noOldQueue.filter (!bounded.contains ·)))
      [verified,witness,``VerifiedMain.only]

private def checkMixed (bounded executions : List Name) (isolated : NameSet) : CoreM Unit := do
  let header := (← getEnv).header
  let shared := [
    `Theseus.Library.Dynamic.Storage,`Theseus.Library.Dynamic.New,`Theseus.Library.Reverse.ClientArray,
    `Theseus.Library.Dynamic.Array,`Theseus.Library.Dynamic.Bounds,`Theseus.Library.Dynamic.Delete,
    `Theseus.Library.Dynamic.Ownership,`Theseus.Library.Dynamic.Rules,`Theseus.Library.Dynamic.Rollback,
    `Theseus.Library.Catch,`Theseus.Library.Queue.ClientArray,`Theseus.Library.ScalarExit,
    `Theseus.Library.IntList.Public,`Theseus.Library.IntList.Model,`Theseus.Library.IntList.Action,
    `Theseus.Library.IntList.Automatic,`Theseus.Library.IntList.Contract,`Theseus.Applications.ChainCallerModel,
    `Theseus.Applications.ChainCallerFinish,`Theseus.Applications.ChainCallerEntry,`Theseus.Applications.ChainCallerAction,
    `Theseus.Library.Unique.Public,`Theseus.Library.Unique.Target,`Theseus.Library.Unique.Asset,
    `Theseus.Library.Unique.Contract,`Theseus.Library.Unique.Destroy,`Theseus.Library.Unique.Automatic,
    `Theseus.Library.Unique.Construct,`Theseus.Library.Unique.Apply,`Theseus.Library.Unique.Flow,
    `Theseus.Library.Unique.Account,`Theseus.Library.Unique.Scope,`Theseus.Library.Unique.Cleanup,
    `Theseus.Library.Unique.Leave,`Theseus.Library.Unique.Move,`Theseus.Library.Unique.Spec,
    `Theseus.Library.Unique.Declare]
  let rules := [`Theseus.Applications.Mixed.Owner,`Theseus.Applications.Mixed.Methods,
    `Theseus.Applications.Mixed.List,`Theseus.Applications.Mixed.Register]
  let clients := [`Theseus.Applications.Mixed.Clients]
  let inputs := [`Theseus.Library.Unique.WithValue,`Theseus.Library.IntList.WithValue]
  let witness := [`Theseus.Applications.Mixed.Witness]
  let link := [`Theseus.Applications.Mixed.Link]
  let privateModules := header.moduleNames.toList.filter fun m =>
    ((`Theseus.Library).isPrefixOf m || (`Theseus.Applications).isPrefixOf m ||
      (`Theseus.Trial).isPrefixOf m) && !(shared ++ inputs ++ rules ++ clients).contains m
  importBarrier rules (privateModules ++ inputs ++ clients)
  importBarrier clients privateModules
  importBarrier link witness
  importBarrier witness (rules ++ clients ++ link)
  clientBoundary (clients ++ link)
  let bans := bounded ++ executions ++ [``adequacy]
  for name in header.moduleNames, data in header.moduleData do
    if (rules ++ clients).contains name && !data.constants.isEmpty then
      audit s!"Mixed classes {name}" (data.constants.toList.map (·.name)) bans [] isolated
  let common := [``Framework.Automatic.Complete,``Framework.Automatic.Table.Introduction.liftWith,
    ``Framework.Automatic.Table.Operation.liftWith,``Framework.Automatic.Table.transactWith,
    ``Framework.Automatic.Table.Destructor.sum,``Framework.Automatic.Scalar.cleanupTail,
    ``Framework.Automatic.Scalar.declare,``Framework.Automatic.Scalar.read,
    ``Framework.Automatic.Frame.update,``Memory.leave,``Step]
  let blocked := [``Applications.Owner.implementation,``Applications.Nodes.implementation,
    ``Library.IntList.library,``Library.Unique.library,``VerifiedMain]
  audit "Open scalar after list" [``Applications.Mixed.waiting] (bans ++ blocked)
    (common ++ [``Applications.Mixed.Chains.declare,``Applications.Mixed.Chains.push,
      ``Applications.Mixed.Chains.empty,``Library.IntList.withValue]) isolated
  audit "Open scalar before owner" [``Applications.Mixed.token] (bans ++ blocked)
    (common ++ [``Applications.Mixed.Owner.empty,``Applications.Mixed.Owner.get,
      ``Library.Unique.withValue]) isolated
  for (src,caller,impl,full,verified,safe,execution) in [
      (``Library.IntList.withValue,``Applications.Mixed.waiting,``Applications.Nodes.implementation,
       ``Applications.Mixed.waitingComplete,``Applications.Mixed.waitingVerified,
       ``Applications.Mixed.waitingSafe,``Applications.Mixed.waitingReachable),
      (``Library.Unique.withValue,``Applications.Mixed.token,``Applications.Owner.implementation,
       ``Applications.Mixed.tokenComplete,``Applications.Mixed.tokenVerified,
       ``Applications.Mixed.tokenSafe,``Applications.Mixed.tokenReachable)] do
    audit s!"Linked {caller}" [verified] bans
      [caller,impl,src,full,``VerifiedMain,``Header.Linked,``Framework.Automatic.Complete.verified] isolated
    audit s!"Prefixes {caller}" [safe] bounded [verified,``Step,``adequacy] isolated
    audit s!"Witness {caller}" [execution] [verified,caller,``VerifiedMain,``adequacy]
      [src,``Theseus.run,``initial_sound]
  let models := [`Theseus.Applications.Mixed.ClassModels]
  let openArms := [`Theseus.Applications.Mixed.ClassClients]
  let transport := [`Theseus.Applications.Mixed.ClassProviders]
  let providers := [`Theseus.Applications.Mixed.ClassLink]
  let apiOnly := shared.filter fun m => [`Theseus.Applications,`Theseus.Library.IntList,
    `Theseus.Library.Unique].any (·.isPrefixOf m)
  let old := (privateModules.filter fun m => !(models ++ openArms).contains m) ++ rules ++ clients ++ apiOnly
  importBarrier models (old ++ inputs ++ openArms)
  importBarrier openArms old
  importBarrier transport (witness ++ clients ++ link ++ inputs ++ openArms ++ providers ++
    [`Theseus.Applications.ChainAPI,`Theseus.Applications.Owner,`Theseus.Applications.Mixed.Register])
  importBarrier providers (witness ++ clients ++ link ++ [`Theseus.Applications.Mixed.Register])
  importBarrier witness (models ++ openArms ++ providers)
  clientBoundary (models ++ openArms ++ transport ++ providers)
  let hidden := bans ++ blocked ++ [``Applications.Mixed.waiting,``Applications.Mixed.token,
    ``Applications.Mixed.Chains.declare,``Applications.Mixed.Owner.empty]
  for name in models ++ openArms do
    for mod in header.moduleNames, data in header.moduleData do
      if mod == name then
        audit s!"Class interface {name}" (data.constants.toList.map (·.name)) hidden [] isolated
  audit "Arbitrary class operation sequences"
    [``Framework.Automatic.Class.Cursor.verify,``Framework.Automatic.Class.Cursor.finish,
     ``Framework.Automatic.Class.Cursor.choose] hidden
    [``Framework.Automatic.Class.Cursor.fold,``Framework.Automatic.Class.Cursor.advance,
     ``Framework.Automatic.Class.Cursor.command,``Framework.Automatic.Class.Cursor.resume,
     ``Framework.Automatic.Class.IntCall.invoke,``Framework.Automatic.Class.Query.inspect,
     ``Framework.Automatic.Table.Operation.lift,``Framework.Automatic.Table.Destructor.cleanup,
     ``Framework.Automatic.Run.branch,``Framework.Automatic.Run.inner,
     ``Framework.Automatic.Run.ret,``Framework.Automatic.Run.normal] isolated
  for ruleName in [``Framework.Automatic.Table.Operation.liftWith,
      ``Framework.Automatic.Table.Introduction.liftWith,``Framework.Automatic.Table.Inclusion.introduce,
      ``Framework.Automatic.Table.Inclusion.invoke] do
    audit s!"Inventory transfer {ruleName}" [ruleName] hidden
      [``Framework.Automatic.Table.Inclusion.transfer] isolated
  audit "Method at a nested return"
    [``Framework.Automatic.Table.Operation.returning,``Framework.Automatic.Run.innerCall] hidden
    [``Framework.Automatic.Run.innerExpression,``Framework.Automatic.Table.transactWith,
     ``Framework.Automatic.Table.accessed,``Framework.Automatic.Table.Inclusion.patch,
     ``Framework.Automatic.Frame.update,``Framework.Automatic.earlyJump,``Logic.Indexed.heap.transport,``Logic.Arguments.jumpScope,
     ``Memory.enter,``Memory.leave,``Step] isolated
  audit "Read an outer integer after entering an empty scope"
    [``Framework.Automatic.WithInt.outer] hidden
    [``Framework.Automatic.Table.accessed,``Framework.Automatic.Edit.before,
     ``Logic.Indexed.agreement,``Logic.Indexed.eval_read,``Memory.enter] isolated
  audit "Silent expression in an arbitrary caller ledger"
    [``Framework.Automatic.Expression.literalInt] hidden
    [``Framework.Automatic.Expression.ofSilent,``Logic.Indexed.Rule.lift,``Eval.lit] isolated
  let publicRules := common ++ [``Framework.Automatic.Class.DefaultCtor.start,
    ``Framework.Automatic.Class.Query.inspect,``Framework.Automatic.WithInt.read,
    ``Framework.Automatic.WithInt.declare]
  let bridge := [``Framework.Automatic.Class.Embeds.inclusion,
    ``Framework.Automatic.Table.Inclusion.introduce,``Framework.Automatic.Table.Inclusion.invoke,
    ``Framework.Automatic.Table.Inclusion.drop,``Framework.Automatic.Complete.verified,
    ``VerifiedMain,``Header.Linked]
  for (src,caller,impl,laws,verified,safe,extra) in [
      (``Library.IntList.withValue,``Applications.Mixed.fromList,``Applications.Nodes.implementation,
       ``Applications.Mixed.Chains.laws,``Applications.Mixed.listVerified,``Applications.Mixed.listSafe,
       [``Framework.Automatic.Class.IntCall.invoke,``Applications.Mixed.Chains.insert,
        ``Applications.Mixed.Chains.vacant]),
      (``Library.Unique.withValue,``Applications.Mixed.fromOwner,``Applications.Owner.implementation,
       ``Applications.Mixed.Owner.laws,``Applications.Mixed.ownerVerified,``Applications.Mixed.ownerSafe,
       [``Applications.Mixed.Owner.target])] do
    audit s!"Open class {caller}" [caller] hidden (src :: publicRules ++ extra) isolated
    audit s!"Linked class {caller}" [verified]
      (bans ++ [``Applications.Mixed.waiting,``Applications.Mixed.token])
      (caller :: impl :: laws :: bridge) isolated
    audit s!"Class safety {caller}" [safe] bounded [verified,``Step,``adequacy] isolated

private def checkSlots (localRules : List Name) (isolated : NameSet) : CoreM Unit := do
  let header := (← getEnv).header
  let observers := [`Theseus.Applications.Slots.Body,`Theseus.Applications.Slots.Selected]
  let common := [`Theseus.Library.RefArray.Library,`Theseus.Library.RefArray.Layout,
    `Theseus.Library.RefArray.Model,`Theseus.Library.RefArray.Public,`Theseus.Library.RefArray.Syntax]
  let forbidden := header.moduleNames.toList.filter fun n =>
    ((`Theseus.Library.RefArray).isPrefixOf n && !common.contains n) ||
    ((`Theseus.Applications).isPrefixOf n && !observers.contains n)
  importBarrier observers forbidden
  importBarrier [`Theseus.Applications.Slots.Body] [`Theseus.Library.RefArray.Library]
  let bans := localRules ++ [``Library.RefArray.operations,``Library.RefArray.size,
    ``Library.RefArray.slot,``Library.RefArray.access,``Library.RefArray.implementation]
  for name in header.moduleNames, data in header.moduleData do
    if observers.contains name then
      audit s!"All {name}" (data.constants.toList.map (·.name)) bans [] isolated
  audit "Open slot observers" [``Applications.Slots.original] (``Library.RefArray.library :: bans)
    [``Library.RefArray.Matches,``Applications.Slots.methods,``Applications.Slots.size,
     ``Applications.Slots.slot,``Applications.Slots.access,``Library.RefArray.Handles.project,
     ``Framework.Sites.function,``Library.Method.enter,``Iter.Live.index,``Step] isolated
  audit "Relocated slot observers" [``Applications.Slots.implementation] bans
    [``Applications.Slots.selected,``Applications.Slots.methods,``Applications.Slots.args,
     ``Library.RefArray.library,``Header.Linked,``Framework.layout,``Framework.Layout.member,
     ``Framework.definition,``Framework.Part.formal,``Step] isolated

private def checkSeekClients (seekModules priorSearch bounded executions : List Name)
    (isolated excludeSeek : NameSet) : CoreM Unit := do
  let header := (← getEnv).header
  let seekCallers := header.moduleNames.toList.filter ((`Theseus.Applications.SeekClient).isPrefixOf ·)
  let seekIsolation := seekModules ++ priorSearch ++ [`Theseus.Library.Search.Library,
    `Theseus.Library.Search.Links,`Theseus.Applications.SeekLink,`Theseus.Applications.SeekWitness,
    `Theseus.Applications.SeekResults,`Theseus.Library.Search.Operators,`Theseus.Library.Search.CursorState]
  importBarrier seekCallers seekIsolation
  importBarrier [`Theseus.Applications.SeekClient.Interface] [`Theseus.Library.Search.Pointer,
    `Theseus.Library.Search.Cursor,`Theseus.Applications.SeekGuarded]
  importBarrier [`Theseus.Applications.SeekLink] (priorSearch ++ [`Theseus.Applications.SeekWitness])
  importBarrier [`Theseus.Applications.SeekWitness] (priorSearch ++ seekModules ++ seekCallers)
  clientBoundary [`Theseus.Applications.SeekClient.Public,`Theseus.Applications.SeekLink]
  let mut callerRoots := []
  let mut callerDefs : Std.HashMap Name ConstantInfo := {}
  for mod in header.moduleNames, data in header.moduleData do
    if seekCallers.contains mod then
      for c in data.constants do
        callerRoots := c.name :: callerRoots
        callerDefs := callerDefs.insert c.name c
  -- These generated equations occur independently on both sides of the import barrier.
  let callerGenerated := [
    `Theseus.Library.Search.Caller.Conditions.window.congr_simp,
    `Theseus.Library.Search.Caller.descriptor.eq_1,
    `Theseus.Library.Search.Caller.initialized.eq_1,
    `Theseus.Logic.Indexed.Automatic.Site.after.eq_1]
  let mut excludeSeekClient := excludeSeek
  for mod in header.moduleNames, data in header.moduleData do
    if priorSearch.contains mod then
      for c in data.constants do
        if callerGenerated.contains c.name && !isolated.contains c.name then
          if let some fresh := callerDefs[c.name]? then
            if c.type == fresh.type && c.value? (allowOpaque := true) == fresh.value? (allowOpaque := true) then
              excludeSeekClient := excludeSeekClient.erase c.name
  let abstractSearch := bounded ++ executions ++ [``Library.Search.library,``Applications.Seek.generic,
    ``Applications.Seek.genericAt,``Applications.Seek.implementationAt,``Applications.Seek.implementation,``adequacy]
  audit "Abstract search including private helpers" callerRoots abstractSearch [] excludeSeekClient
  audit "Open caller with framing" [``Applications.SeekClient.verify] abstractSearch
    [``Library.Search.Spec,``Library.Search.Spec.framed,``Library.Search.values.split,``Library.Search.values.join,
     ``Applications.SeekClient.reclaimed,``Applications.SeekClient.cleanup,``Applications.SeekClient.callAt,
     ``Library.Search.RangeSite.grant,``Library.Search.RangeSite.collect,``Step] excludeSeekClient
  for (client,src,verified,safe,witness,result) in [
      (``Applications.SeekClient.pointerCaller,``Library.Search.pointer,``Applications.SeekClient.verifiedPointer,
       ``Applications.SeekClient.safePointer,``Applications.SeekClient.witnessPointer,``Applications.SeekClient.exactPointer),
      (``Applications.SeekClient.cursorCaller,``Library.Search.cursor,``Applications.SeekClient.verifiedCursor,
       ``Applications.SeekClient.safeCursor,``Applications.SeekClient.witnessCursor,``Applications.SeekClient.exactCursor),
      (``Applications.SeekClient.guardedCaller,``Applications.SeekClient.guardedProgram,``Applications.SeekClient.verifiedGuarded,
       ``Applications.SeekClient.safeGuarded,``Applications.SeekClient.witnessGuarded,``Applications.SeekClient.exactGuarded)] do
    audit s!"Abstract search caller {client}" [client] abstractSearch
      [src,``Framework.Aggregate.close,``Framework.Aggregate.arguments,``Framework.Aggregate.parse,
       ``Framework.ResultGuard.returnAt,``Applications.SeekClient.interface,``Applications.SeekClient.callAt,
       ``Applications.SeekClient.cleanup,``Library.Search.Spec.framed] excludeSeekClient
    audit s!"Search proof {verified}" [verified] (bounded ++ executions ++ [``adequacy])
      [client,src,``Applications.Seek.implementation,``Header.Linked] excludeSeekClient
    audit s!"Search prefixes {safe}" [safe] bounded
      [verified,``Step,``adequacy] excludeSeekClient
    audit s!"Search execution {witness}" [witness] [``VerifiedMain,``adequacy,client,verified]
      [src,``Theseus.run,``initial_sound]
    audit s!"Exact search result {result}" [result] [] [verified,witness,``VerifiedMain.only]

private def checkOwnerClients (ownerModules ownerForbidden oldOwner : List Name)
    (isolated : NameSet) : CoreM Unit := do
  let header := (← getEnv).header
  let owningAPI := [`Theseus.Applications.OwnerLedger,`Theseus.Applications.OwnerMethod,
    `Theseus.Applications.OwnerInside,
    `Theseus.Applications.OwnerObserve,`Theseus.Applications.OwnerUpdate,
    `Theseus.Applications.OwnerDeclare,`Theseus.Applications.OwnerTransfer,
    `Theseus.Applications.OwnerRegistration]
  let owningInputs := [`Theseus.Library.Unique.ProgramA,`Theseus.Library.Unique.ProgramB,
    `Theseus.Library.Unique.Interleaved]
  let owningClients := [`Theseus.Applications.OwnerClientA,`Theseus.Applications.OwnerClientB,
    `Theseus.Applications.OwnerClientC]
  let owningImports := [`Theseus.Library.Unique.Declare,`Theseus.Library.Unique.Readopt]
  let owningLinks := `Theseus.Library.Unique.Links :: (owningImports ++ owningInputs)
  let owningOld := ownerForbidden.filter (!owningLinks.contains ·)
  let owningPrivate := [`Theseus.Library.Unique.Library,`Theseus.Library.Unique.Publish,
    `Theseus.Library.Unique.Transfer,`Theseus.Library.Unique.Record,`Theseus.Library.Unique.Layout,
    `Theseus.Library.Unique.Links]
  let owningBlocked := owningOld ++ owningPrivate ++ ownerModules ++
    [`Theseus.Applications.OwnerClientLink,`Theseus.Applications.OwnerWitness,
     `Theseus.Applications.OwnerCompat,`Theseus.Applications.OwnerClientCompat,
     `Theseus.Applications.OwnerExact]
  importBarrier owningAPI (owningBlocked ++ owningInputs ++ owningClients)
  for mod in owningClients, source in owningInputs do
    importBarrier [mod] (owningBlocked ++ owningInputs.erase source ++ owningClients.erase mod)
  importBarrier [`Theseus.Applications.OwnerClientLink] (owningOld ++
    [`Theseus.Applications.OwnerCompat,`Theseus.Applications.OwnerWitness,
     `Theseus.Applications.OwnerClientCompat,`Theseus.Applications.OwnerExact])
  importBarrier [`Theseus.Applications.OwnerWitness] (owningAPI ++ owningClients ++ ownerModules ++ owningOld)
  clientBoundary (owningClients ++ [`Theseus.Applications.OwnerClientLink,
    `Theseus.Applications.OwnerClientCompat,`Theseus.Applications.OwnerRegistration])
  let oldOwning := oldOwner.filter fun n => n != `Theseus.Library.Unique.programA &&
    n != `Theseus.Library.Unique.programB
  let noBodies := oldOwning ++ [`Theseus.Applications.Owner,`Theseus.Library.Unique.library,
    `Theseus.Library.Unique.Caller,`Theseus.Library.Unique.linkA,`Theseus.Library.Unique.linkB]
  for mod in header.moduleNames, data in header.moduleData do
    if owningAPI.contains mod || owningClients.contains mod then
      audit s!"Independent client {mod}" (data.constants.toList.map (·.name)) noBodies [] isolated
    if mod == `Theseus.Applications.OwnerClientLink || mod == `Theseus.Applications.OwnerClientCompat then
      audit s!"Independent link {mod}" (data.constants.toList.map (·.name)) oldOwning [] isolated
  audit "Read inside an empty lexical scope" [``Framework.Automatic.Inside.deref]
    (``Framework.Automatic.Expression.deref :: `Theseus.Applications :: noBodies)
    [``Framework.Automatic.Inside,``Framework.Automatic.insideResult,
     ``Indexed.heap.transport,``Memory.designate,``Memory.load] isolated
  audit "Return the post-observation frame" [``Framework.Automatic.Inside.returning]
    (`Theseus.Applications :: noBodies)
    [``Framework.Automatic.Inside,``Framework.Automatic.Returning,
     ``Indexed.heap.transport,``Arguments.jumpScope] isolated
  audit "Return an expression through cleanup" [``Framework.Automatic.Run.innerExpression]
    (``Framework.Automatic.Run.innerCall :: `Theseus.Applications :: noBodies)
    [``Framework.Automatic.Returning,``Framework.Automatic.Cleanup,
     ``Framework.Automatic.Cleanup.returned,``Arguments.block,``Framework.Automatic.earlyJump] isolated
  audit "Owner observation in a returning scope" [``Applications.Owning.getInside]
    (``Applications.Owning.get :: noBodies)
    [``Applications.Owning.nestedStable,``Applications.Owning.stable,``Applications.Owning.observe,
     ``Library.Unique.Get,``Framework.Take.rule,``Framework.Automatic.Inside] isolated
  audit "Short circuit with a live owner"
    [``Framework.Automatic.Expression.gate,``Framework.Automatic.Expression.negate,
     ``Framework.Automatic.Local.literalInt]
    (`Theseus.Applications :: noBodies)
    [``Framework.Automatic.Right,``Framework.Automatic.Expression,``Framework.Automatic.Frame,
     ``Step,``wp,``Eval.lit] isolated
  let lexicalCalls := [``Framework.Automatic.Frame.update,``Framework.Automatic.Run.branch,
    ``Framework.Automatic.Expression.binary,``Framework.Automatic.Expression.deref,
    ``Framework.Automatic.Edit.before,``Framework.Automatic.Edit.after,``Library.Unique.Spec,
    ``Applications.Owning.cleanup,``Applications.Owning.fresh,``Applications.Owning.read,
    ``Applications.Owning.get,``Applications.Owning.borrow]
  audit "Move constructor then observe" [``Applications.Owning.first] noBodies
    (``Library.Unique.programA :: ``Applications.Owning.move :: ``Framework.Automatic.Run.ret :: lexicalCalls) isolated
  audit "Move, self, release, unwind" [``Applications.Owning.second] noBodies
    ([``Library.Unique.programB,``Applications.Owning.empty,``Applications.Owning.assign,
      ``Applications.Owning.resetNew,``Applications.Owning.resetNull,``Applications.Owning.self,
      ``Applications.Owning.take,``Library.Unique.Spec.readopt,``Framework.Automatic.Run.raise,
      ``Framework.Automatic.unwind,``Framework.Automatic.receive,``Library.Catch.retire] ++ lexicalCalls) isolated
  audit "Five local owners" [``Applications.Owning.alternate] noBodies
    ([``Library.Unique.interleaved,``Applications.Owning.assign,``Applications.Owning.move,
      ``Applications.Owning.take,``Framework.Automatic.Run.ret] ++ lexicalCalls) isolated
  audit "Independent owners and clients" [``Applications.Owning.verifiedA,``Applications.Owning.verifiedB,
    ``Applications.Owning.verifiedC,``Applications.Owning.originalA,``Applications.Owning.originalB]
    oldOwning [``Applications.Owning.first,``Applications.Owning.second,``Applications.Owning.alternate,
      ``Applications.Owner.implementation,``Library.Unique.linkA,``Library.Unique.linkB,
      ``Applications.Owning.linked,``Framework.Automatic.Complete.verified] isolated
  audit "Five owner witness" [``Applications.Owning.reachable] [``VerifiedMain,``Segment,``wp]
    [``Library.Execution.completed,``OutcomeOf]
  audit "Independent owner results" [``Applications.Owning.exactA,``Applications.Owning.exactB,
    ``Applications.Owning.exactC]
    [``Library.Unique.implementation,``Library.Unique.verifiedA,``Library.Unique.verifiedB]
    [``Applications.Owning.verifiedA,``Applications.Owning.verifiedB,``Applications.Owning.verifiedC,
     ``Library.Unique.witnessA,``Library.Unique.witnessB,``Applications.Owning.reachable,``VerifiedMain.only]
  let exactClients := [`Theseus.Applications.OwnerInput,`Theseus.Applications.OwnerLaunchA,
    `Theseus.Applications.OwnerLaunchB]
  let exactLink := `Theseus.Applications.OwnerLaunch
  let syntaxModule := `Theseus.Library.Unique.ClientSyntax
  let entryModule := `Theseus.Library.Unique.ClientEntry
  let priorClients := owningClients ++ [`Theseus.Applications.OwnerClientLink,
    `Theseus.Applications.OwnerClientCompat,`Theseus.Applications.OwnerExact,
    `Theseus.Applications.OwnerWitness,`Theseus.Applications.OwnerCompat]
  importBarrier exactClients (exactLink :: (owningBlocked.erase syntaxModule ++ owningInputs ++ priorClients))
  importBarrier [exactLink] (priorClients ++ ((owningOld.erase syntaxModule).erase entryModule))
  importBarrier [`Theseus.Applications.OwnerLaunchA] [`Theseus.Applications.OwnerLaunchB]
  importBarrier [`Theseus.Applications.OwnerLaunchB] [`Theseus.Applications.OwnerLaunchA]
  clientBoundary (exactLink :: exactClients)
  let noLaunch := oldOwning ++ [`Theseus.Applications.Owning.first,`Theseus.Applications.Owning.second,
    `Theseus.Library.Unique.Caller.first,`Theseus.Library.Unique.Caller.second]
  let noLaunchBodies := noLaunch ++ [`Theseus.Applications.Owner,`Theseus.Library.Unique.library,
    `Theseus.Library.Unique.programA,`Theseus.Library.Unique.programB,`Theseus.Library.Unique.linkA,
    `Theseus.Library.Unique.linkB,`Theseus.Library.Unique.entryA,`Theseus.Library.Unique.entryB]
  for mod in header.moduleNames, data in header.moduleData do
    if exactClients.contains mod || mod == exactLink then
      audit s!"Unique launch declarations in {mod}" (data.constants.toList.map (·.name))
        (if mod == exactLink then noLaunch else noLaunchBodies) [] isolated
  audit "Unique original move caller" [``Applications.Owning.callerA] noLaunchBodies
    ([``Library.Unique.Caller.EntryA,``Applications.Owning.firstFile,
      ``Applications.Owning.move,``Framework.Automatic.Run.ret,
      ``Framework.Automatic.Complete.verified] ++ lexicalCalls) isolated
  audit "Unique original exceptional caller" [``Applications.Owning.callerB] noLaunchBodies
    ([``Library.Unique.Caller.EntryB,``Applications.Owning.secondFile,``Applications.Owning.empty,
      ``Applications.Owning.assign,``Applications.Owning.resetNew,``Applications.Owning.resetNull,
      ``Applications.Owning.self,``Applications.Owning.take,``Library.Unique.Spec.readopt,
      ``Framework.Automatic.Run.raise,``Framework.Automatic.unwind,``Framework.Automatic.receive,
      ``Library.Catch.retire,``Framework.Automatic.Complete.verified] ++ lexicalCalls) isolated
  for (link, caller, entry, headerProof) in [
      (``Applications.Owning.Launch.verifiedA,``Applications.Owning.callerA,
       ``Library.Unique.entryA,``Library.Unique.linkA),
      (``Applications.Owning.Launch.verifiedB,``Applications.Owning.callerB,
       ``Library.Unique.entryB,``Library.Unique.linkB)] do
    audit s!"Unique launch {link}" [link] noLaunch
      [caller,entry,headerProof,``Applications.Owner.implementation] isolated
  let bonusSources := [`Theseus.Library.Bonus.Bonus,`Theseus.Library.Bonus.BonusAlt]
  let bonusPrograms := [`Theseus.Library.Bonus.Payment,`Theseus.Library.Bonus.PaymentAlt]
  let remittance := [`Theseus.Applications.Remit,`Theseus.Applications.RemitLink,
    `Theseus.Applications.RemitWitness,`Theseus.Applications.RemitExact]
  clientBoundary [`Theseus.Applications.Remit,`Theseus.Applications.RemitLink,`Theseus.Applications.Credit]
  importBarrier [`Theseus.Applications.Remit] (owningBlocked ++ owningInputs ++ owningClients ++ bonusSources ++
    [`Theseus.Library.Bonus.PaymentAlt,`Theseus.Applications.Credit,
     `Theseus.Applications.RemitLink,`Theseus.Applications.RemitWitness,`Theseus.Applications.RemitExact])
  importBarrier [`Theseus.Applications.Credit] (owningAPI ++ ownerModules ++ bonusPrograms ++ remittance)
  importBarrier [`Theseus.Applications.RemitLink] (owningOld ++ owningClients ++ owningInputs ++
    [`Theseus.Applications.OwnerCompat,`Theseus.Applications.OwnerWitness,
     `Theseus.Applications.RemitWitness,`Theseus.Applications.RemitExact])
  importBarrier [`Theseus.Applications.RemitWitness] (ownerModules ++ owningOld ++ owningAPI ++
    [`Theseus.Applications.Credit,`Theseus.Applications.Remit,`Theseus.Applications.RemitLink])
  let openPayment := noBodies ++ [`Theseus.Applications.Credit,`Theseus.Library.Bonus.bonus,
    `Theseus.Library.Bonus.bonusAlt,`Theseus.Library.Bonus.paymentAlt]
  for mod in header.moduleNames, data in header.moduleData do
    if mod == `Theseus.Applications.Remit || mod == `Theseus.Applications.RemitLink ||
        mod == `Theseus.Applications.Credit then
      audit s!"Independent composition {mod}" (data.constants.toList.map (·.name))
        (if mod == `Theseus.Applications.Remit then openPayment else oldOwner) [] isolated
  audit "One open client using two contracts" [``Applications.Settlement.pay] openPayment
    ([``Library.Bonus.payment,``Framework.Automatic.Observation.silent,
      ``Framework.Automatic.Expression.ordered,``Framework.Automatic.computeAdd,
      ``Applications.Owning.assign,``Framework.Automatic.Run.raise,
      ``Framework.Automatic.unwind,``Framework.Automatic.receive] ++ lexicalCalls) isolated
  let paymentChecks := [``Applications.Settlement.pay,``Applications.Owner.implementation,
    ``Framework.Automatic.Complete.verified,``Framework.Automatic.Observation.evaluated]
  audit "Literal observation" [``Applications.Settlement.verified] (``Applications.Credit.summed :: oldOwner)
    (``Applications.Credit.single :: ``Library.Bonus.bonus :: paymentChecks) isolated
  audit "Computed observation" [``Applications.Settlement.verifiedAlt] (``Applications.Credit.single :: oldOwner)
    (``Applications.Credit.summed :: ``Library.Bonus.bonusAlt :: ``Library.Bonus.paymentAlt ::
      ``Framework.Read.add :: paymentChecks) isolated
  for root in [``Applications.Settlement.witness,``Applications.Settlement.witnessAlt] do
    audit "Independent payment witness" [root] [``VerifiedMain,``Segment,``wp]
      [``Library.Execution.completed,``OutcomeOf]
  audit "Both payment results" [``Applications.Settlement.exactFirst,``Applications.Settlement.exactSecond]
    [``Library.Unique.implementation] [``Applications.Settlement.verified,``Applications.Settlement.verifiedAlt,
      ``Applications.Settlement.witness,``Applications.Settlement.witnessAlt,``VerifiedMain.only]

private def checkLists (bounded executions localRules pairs : List Name) (isolated : NameSet) : CoreM Unit := do
  let header := (← getEnv).header
  let listState := [`Theseus.Library.IntList.Addition,`Theseus.Library.IntList.PushResult,
    `Theseus.Library.IntList.Closing,`Theseus.Library.IntList.Physical,`Theseus.Library.IntList.View,
    `Theseus.Library.IntList.Removal,`Theseus.Library.IntList.Drain,
    `Theseus.Library.IntList.Effects,`Theseus.Library.IntList.Turn]
  -- Allow only data, abstract interfaces, representation lemmas, physical
  -- transports and the scalar node delete rule. New body or caller files
  -- must never become available just by choosing an unlisted module name.
  let listFoundation := listState ++ [`Theseus.Library.IntList.Public,`Theseus.Library.IntList.Model,
    `Theseus.Library.IntList.Action,`Theseus.Library.IntList.Automatic,`Theseus.Library.IntList.Contract,
    `Theseus.Library.IntList.Layout,`Theseus.Library.IntList.Reach,`Theseus.Library.IntList.Ownership,
    `Theseus.Library.IntList.Representation,`Theseus.Library.IntList.Exchange,
    `Theseus.Library.IntList.Environment,`Theseus.Library.IntList.Retire,`Theseus.Library.IntList.Delete,
    `Theseus.Library.IntList.Extension,`Theseus.Library.IntList.Detach]
  let originalList := header.moduleNames.toList.filter fun mod =>
    (`Theseus.Library.IntList).isPrefixOf mod && !listFoundation.contains mod
  let nodeRules := [`Theseus.Applications.ChainCursor,`Theseus.Applications.ChainLaw,`Theseus.Applications.ChainAccess]
  let methods := nodeRules ++ [`Theseus.Applications.ChainPair,`Theseus.Applications.ChainInsert,
    `Theseus.Applications.ChainAPI,`Theseus.Applications.ChainTurn,`Theseus.Applications.ChainPop,
    `Theseus.Applications.ChainOutput,`Theseus.Applications.ChainBirth,`Theseus.Applications.ChainEnd,
    `Theseus.Applications.ChainLifetime,`Theseus.Applications.ChainClear,`Theseus.Applications.ChainPublic]
  let oldMethods := originalList.erase `Theseus.Library.IntList.Library
  importBarrier nodeRules originalList
  importBarrier methods oldMethods
  -- Unfolding shared definitions independently generates these equations
  -- in both branches. Check the complete proof expressions in this case.
  let generatedListEq := [`Theseus.Library.IntList.prepend.eq_1,`Theseus.Library.IntList.pushed.eq_1,
    `Theseus.Library.IntList.Fresh.before.eq_1,
    `Theseus.Library.IntList.Fresh.named.eq_1,`Theseus.Library.IntList.Fresh.scheduled.eq_1,
    `Theseus.Library.IntList.Fresh.site.eq_1,`Theseus.Library.IntList.ctorName.eq_1,
    `Theseus.Library.OneField.tail.eq_1,`Theseus.ctorCode.eq_1]
  let mut methodDefs : Std.HashMap Name ConstantInfo := {}
  for mod in header.moduleNames, data in header.moduleData do
    if methods.contains mod || listState.contains mod || pairs.contains mod then
      for c in data.constants do methodDefs := methodDefs.insert c.name c
  let mut oldListDecls := isolated
  for mod in header.moduleNames, data in header.moduleData do
    if oldMethods.contains mod then
      for c in data.constants do
        if generatedListEq.contains c.name then
          if let some again := methodDefs[c.name]? then
            if c.type == again.type && c.value? (allowOpaque := true) == again.value? (allowOpaque := true) then
              continue
        oldListDecls := oldListDecls.insert c.name
  for mod in header.moduleNames, data in header.moduleData do
    if methods.contains mod then
      audit s!"List method helpers {mod}" (data.constants.toList.map (·.name)) localRules [] oldListDecls
  let methodFacts := [``Framework.Definition.link,``Header.Linked.function,``Applications.Nodes.realize,
    ``Library.IntList.representation.exchange,``wp]
  audit "List iteration and disposal" [``Applications.Nodes.clear] localRules
    (methodFacts ++ [``Framework.While.consume,``Framework.While.prove,``Framework.Flow.withPointer,
      ``Framework.ReceiverField.write,``Framework.Definition.voidMethod,``Framework.NullTest.nonempty,
      ``Library.IntList.NodeAt.delete,``Library.IntList.Ready.clear_effect]) oldListDecls
  audit "List observation" [``Applications.Nodes.empty] localRules
    (methodFacts ++ [``Framework.Definition.observe,``Framework.ReceiverField.read,
      ``Framework.NullTest.vacant,``Library.IntList.empty_effect]) oldListDecls
  audit "List reversal" [``Applications.Nodes.reverse] localRules
    (methodFacts ++ [``Framework.While.stable,``Framework.Silent.localPointer,``Framework.parked.updated,
      ``Framework.Definition.stableMethod,``Library.IntList.Ready.reverse_effect]) oldListDecls
  audit "No intermediate allocation" [``Applications.Nodes.reverseSilent] localRules
    [``Applications.Nodes.stableTurn,``Stable.silent,``AllocationTrace.observe] oldListDecls
  audit "List output" [``Applications.Nodes.pop] localRules
    [``Framework.Guarded.early,``Framework.Guarded.allow,``Framework.Definition.localReturn,
     ``Framework.Guarded.pointerReturn,``Library.IntList.Ready.pop_effect,``Library.IntList.NodeAt.delete,
     ``Library.IntList.representation.exchange,``Indexed.write,``wp] oldListDecls
  audit "List constructor" [``Applications.Nodes.construct] localRules
    [``Framework.Destination.build,``Header.Linked.record,``Library.IntList.issue,``wp] oldListDecls
  audit "List destructor" [``Applications.Nodes.destroy] localRules
    [``Framework.Definition.finalCall,``Applications.Nodes.clearPath,``Library.OneField.teardown,
     ``Library.IntList.representation.retire,``wp] oldListDecls
  audit "List insertion" [``Applications.Nodes.push] localRules
    (methodFacts ++ [``Framework.Definition.mutator,``Framework.Pair.Allocation.make,``Library.Initializer.two,
      ``Framework.Pair.Allocation.transfer,``Framework.Pair.Selected.ofLink,``Indexed.assign_after,
      ``Library.IntList.Ready.push_effect]) oldListDecls
  audit "Complete list implementation" [``Applications.Nodes.implementation] localRules
    [``Applications.Nodes.construct,``Applications.Nodes.destroy,``Applications.Nodes.invoke,``Framework.While.stable,
     ``Applications.Nodes.push,``Applications.Nodes.pop,``Applications.Nodes.clear,``Applications.Nodes.reverse,
     ``Applications.Nodes.empty,``Library.IntList.representation.exchange,``wp] oldListDecls
  let previousList := [`Theseus.Library.IntList.Link,`Theseus.Library.IntList.Results,
    `Theseus.Library.IntList.Implementation,`Theseus.Library.IntList.Methods,
    `Theseus.Library.IntList.Push,`Theseus.Library.IntList.Reverse,`Theseus.Library.IntList.Clear,
    `Theseus.Library.IntList.Construct,`Theseus.Library.IntList.Destruct]
  importBarrier [`Theseus.Applications.ChainLink,`Theseus.Applications.ChainResult] previousList
  let oldImplementation := [``Library.IntList.implementation,``Library.IntList.invoke_spec,
    ``Library.IntList.verified,``Library.IntList.complete,``Library.IntList.entry]
  audit "New list provider with original client" [``Applications.Nodes.verified,``Applications.Nodes.complete]
    (oldImplementation ++ bounded ++ executions ++ [``adequacy])
    [``Applications.Nodes.implementation,``Library.IntList.Client.verify,``Library.IntList.linked,
     ``Applications.Nodes.launch] isolated
  audit "New provider prefixes" [``Applications.Nodes.safe] (oldImplementation ++ bounded)
    [``Applications.Nodes.verified,``adequacy,``Step] isolated
  audit "List provider and independent witness" [``Applications.Nodes.answer] (``explore :: oldImplementation)
    [``Applications.Nodes.verified,``Library.IntList.witness,``VerifiedMain.only]
  let listInputs := [`Theseus.Library.IntList.ClientSyntax,`Theseus.Library.IntList.Program,
    `Theseus.Library.IntList.Interleaved]
  let listPublic := [`Theseus.Library.IntList.Public,`Theseus.Library.IntList.Model,
    `Theseus.Library.IntList.Action,`Theseus.Library.IntList.Automatic,`Theseus.Library.IntList.Contract]
  let listBlocked := header.moduleNames.toList.filter fun mod =>
    (`Theseus.Library.IntList).isPrefixOf mod && !listPublic.contains mod && !listInputs.contains mod
  let listCalls := [`Theseus.Applications.ChainCallerModel,`Theseus.Applications.ChainCallerFinish,
    `Theseus.Applications.ChainCallerEntry,`Theseus.Applications.ChainCallerAction,
    `Theseus.Applications.ChainCallerPop,`Theseus.Applications.ChainCallerRead,
    `Theseus.Applications.ChainCallerRegister]
  let listPrograms := [`Theseus.Applications.ChainCallerGeneric,`Theseus.Applications.ChainCallerOpen,
    `Theseus.Applications.ChainCallerSample]
  let listBoundaries := [`Theseus.Applications.ChainCallerCompat,`Theseus.Applications.ChainCallerNative,
    `Theseus.Applications.ChainCallerWitness,`Theseus.Applications.ChainCallerExact,
    `Theseus.Applications.ChainLink,`Theseus.Applications.ChainResult]
  let blockedCalls := methods ++ listBlocked ++ listBoundaries
  importBarrier listCalls (blockedCalls ++ listPrograms ++ listInputs)
  for mod in listPrograms, source in listInputs do
    importBarrier [mod] (blockedCalls ++ listPrograms.erase mod ++ listInputs.erase source)
  let oldCallers := header.moduleNames.toList.filter fun mod =>
    mod.toString.startsWith "Theseus.Library.IntList.Client"
  importBarrier [`Theseus.Applications.ChainCallerNative]
    (previousList ++ oldCallers ++ [`Theseus.Applications.ChainCallerGeneric,
      `Theseus.Applications.ChainCallerCompat,`Theseus.Applications.ChainCallerWitness,
      `Theseus.Library.IntList.Witness,`Theseus.Library.IntList.Trace,`Theseus.Applications.ChainLink])
  importBarrier [`Theseus.Applications.ChainCallerWitness]
    (previousList ++ oldCallers ++ methods ++ listCalls ++ listPrograms)
  clientBoundary (listPrograms ++ [`Theseus.Applications.ChainCallerRegister,
    `Theseus.Applications.ChainCallerCompat,`Theseus.Applications.ChainCallerNative])
  let noOldCalls := oldImplementation ++ bounded ++ executions ++ [``adequacy,
    `Theseus.Library.IntList.Client,`Theseus.Library.IntList.Caller.script,
    `Theseus.Library.IntList.Caller.Context,`Theseus.Library.IntList.Caller.Pair,
    `Theseus.Applications.Nodes.verified,`Theseus.Applications.Nodes.complete,
    `Theseus.Applications.Nodes.launch]
  let abstractLists := noOldCalls ++ [`Theseus.Applications.Nodes,`Theseus.Library.IntList.concrete,
    `Theseus.Library.IntList.representation,`Theseus.Library.IntList.library]
  for mod in header.moduleNames, data in header.moduleData do
    if listCalls.contains mod || listPrograms.contains mod || mod == `Theseus.Applications.ChainCallerCompat then
      audit s!"Independent list client {mod}" (data.constants.toList.map (·.name)) abstractLists [] isolated
  let throughList := [``Library.IntList.Spec,``Applications.Lists.declare,``Applications.Lists.scalar,
    ``Applications.Lists.push,``Applications.Lists.pop,``Applications.Lists.reverse,``Applications.Lists.early,
    ``Applications.Lists.discharge,``Framework.Automatic.Table.transact,``Framework.Automatic.Frame.update,
    ``Framework.Automatic.Table.accessed,``Framework.Automatic.Table.Destructor.all,
    ``Framework.Automatic.Table.Destructor.cleanup,``Framework.Automatic.Table.actions,
    ``Framework.Automatic.Run.inner,``Framework.Automatic.Run.branch,``Library.ScalarExit.destroy,
    ``Indexed.retire_array,``Indexed.Automatic.Site.declareInt,``Indexed.Automatic.Site.intIssue,``Indexed.agreement]
  audit "Automatic symbolic list family" [``Applications.Lists.complete] abstractLists
    (``Library.IntList.Caller.Entry :: ``Applications.Lists.clear :: throughList) isolated
  audit "Unchanged list family interface" [``Applications.Lists.original,``Applications.Lists.verify] abstractLists
    [``Library.IntList.Caller.Complete,``Applications.Lists.complete,``Framework.Automatic.Complete.verified] isolated
  audit "Automatic initial list client" [``Applications.Lists.first]
    (`Theseus.Library.IntList.Caller :: abstractLists) (``Library.IntList.program :: throughList) isolated
  audit "Interleaved list clients" [``Applications.Lists.second]
    (`Theseus.Library.IntList.Caller :: abstractLists)
    (``Library.IntList.interleaved :: ``Applications.Lists.empty :: ``Applications.Lists.clear :: throughList) isolated
  audit "Independent list linking" [``Applications.Lists.verified,``Applications.Lists.verifiedOther]
    noOldCalls [``Applications.Lists.first,``Applications.Lists.second,``Applications.Nodes.implementation,
      ``Library.IntList.linked,``Applications.Lists.link,``Framework.Automatic.Complete.verified] isolated
  audit "List outcome prefixes" [``Applications.Lists.safe,``Applications.Lists.safeOther]
    (oldImplementation ++ bounded) [``Applications.Lists.verified,``Applications.Lists.verifiedOther,
      ``adequacy,``Step] isolated
  audit "Independent list witness" [``Applications.Lists.reachable] [``wp,``VerifiedMain,``Segment]
    [``Library.Execution.completed,``OutcomeOf]
  audit "Both list observations" [``Applications.Lists.exactFirst,``Applications.Lists.exactOther]
    oldImplementation [``Applications.Lists.verified,``Applications.Lists.verifiedOther,
      ``Library.IntList.witness,``Applications.Lists.reachable,``VerifiedMain.only]
  importBarrier listState originalList
  for mod in header.moduleNames, data in header.moduleData do
    if listState.contains mod then
      audit s!"List representation {mod}" (data.constants.toList.map (·.name))
        (bounded ++ executions ++ [``Segment,``wp,``VerifiedMain,``Library.IntList.implementation]) [] isolated

private def checkMatched (blocked : List Name) (isolated : NameSet) : CoreM Unit := do
  let forbidden := [`Theseus.Library.Queue.ClientA,`Theseus.Library.Queue.ClientB,
    `Theseus.Library.Queue.Implementation,`Theseus.Library.Queue.Link,`Theseus.Library.Reverse.Body,
    `Theseus.Library.Reverse.Link,`Theseus.Library.IntList.Implementation,`Theseus.Library.IntList.Link,
    `Theseus.Library.IntList.Client,`Theseus.Library.Search.Implementation,`Theseus.Library.Search.Client,
    `Theseus.Library.Search.Link]
  importBarrier [`Theseus.Applications.ReverseOriginalLink,`Theseus.Applications.ChainOriginalLink,
    `Theseus.Applications.QueueOriginalLink,`Theseus.Applications.SeekOriginalLink] forbidden
  let queue := [`Theseus.Applications.QueueOriginalA,`Theseus.Applications.QueueOriginalB]
  importBarrier queue [`Theseus.Library.Queue.A,`Theseus.Library.Queue.B,`Theseus.Library.Queue.Library,
    `Theseus.Library.Queue.Representation,`Theseus.Library.Queue.ClientStart,`Theseus.Applications.QueueAPI]
  clientBoundary queue
  for (caller,link,source) in [
      (``Applications.Bounded.originalA,``Applications.Bounded.compareA,``Library.Queue.linkA),
      (``Applications.Bounded.originalB,``Applications.Bounded.compareB,``Library.Queue.linkB)] do
    audit "Matched borrowed client" [caller] (``Applications.Bounded.implementation :: blocked)
      [``Library.Queue.Client.Entry,``Framework.Borrowed.verify,``Framework.Borrowed.Plan.guard,
       ``Framework.Borrowed.Finish.object,``Indexed.retire_array] isolated
    audit "Matched borrowed link" [link] blocked [caller,source,``Applications.Bounded.implementation] isolated
  audit "Matched range link" [``Applications.Range.compare] blocked
    [``Applications.Range.implementation,``Library.Reverse.matches_program,``Library.Reverse.source_valid,
     ``Library.Reverse.Client.caller] isolated
  audit "Matched list link" [``Applications.Lists.compare] blocked
    [``Applications.Lists.verify,``Applications.Nodes.launch,``Library.IntList.linked,
     ``Applications.Nodes.implementation] isolated
  for (link,source,entry) in [
      (``Applications.SeekClient.compareCursor,``Library.Search.linkCursor,``Library.Search.entryCursor),
      (``Applications.SeekClient.comparePointer,``Library.Search.linkPointer,``Library.Search.entryPointer)] do
    audit "Matched search link" [link] blocked [``Applications.SeekClient.verify,
      ``Applications.Seek.implementation,``Applications.Seek.generic,source,entry] isolated

private def checkRecovery (bounded executions : List Name) (isolated : NameSet) : CoreM Unit := do
  let header := (← getEnv).header
  let ordered := [`Theseus.Framework.Resumption,`Theseus.Framework.OrderedRef,
    `Theseus.Framework.OrderedRefMode]
  let earlier := [`Theseus.Logic.GuardLifecycle,`Theseus.Logic.Guard,`Theseus.Logic.GuardLink,
    `Theseus.Logic.GuardIris,`Theseus.Logic.GuardActions,`Theseus.Logic.RestoreVerified,
    `Theseus.Logic.RestoreMain,`Theseus.Logic.RestoreClient,`Theseus.Logic.RestoreResults,
    `Theseus.Logic.Bump,`Theseus.Logic.Link,`Theseus.Logic.Witnesses,
    `Theseus.Applications.RestoreAttempt,`Theseus.Applications.RestoreLink]
  let baseProvider := [`Theseus.Applications.RestoreActivated,`Theseus.Applications.RestoreActivatedLink,
    `Theseus.Applications.RestoreLifecycle,`Theseus.Applications.RestoreCleanup]
  let recovery := [`Theseus.Applications.RecoverContracts,`Theseus.Applications.RecoverActivated,
    `Theseus.Applications.RecoverLifecycle,`Theseus.Applications.RecoverProvider]
  let invocation := [`Theseus.Applications.RestoreTrace,`Theseus.Applications.RecoverTrace,
    `Theseus.Applications.RestoreOpen,`Theseus.Applications.RecoverOpen,
    `Theseus.Applications.RestoreDispatch]
  let guardBoundaries := [`Theseus.Applications.RestoreNative,
    `Theseus.Applications.RestoreCompare,`Theseus.Applications.RestoreResults,
    `Theseus.Applications.RecoverWitness,`Theseus.Applications.BranchWitness,
    `Theseus.Applications.RestoreExact]
  let publicSpec := [`Theseus.Applications.AttemptAt]
  let source := [`Theseus.Library.Guard.Recovered]
  importBarrier ordered (earlier ++ [`Theseus.Logic.GuardSpec,`Theseus.Logic.GuardModel,
    `Theseus.Logic.Programs] ++ header.moduleNames.toList.filter (fun m =>
      [`Theseus.Applications,`Theseus.Library,`Theseus.Trial].any (·.isPrefixOf m)))
  importBarrier publicSpec (ordered ++ invocation ++ earlier ++ baseProvider ++ recovery ++ source ++ guardBoundaries)
  importBarrier invocation (earlier ++ baseProvider ++ recovery ++ guardBoundaries ++
    [`Theseus.Applications.RestoreContracts,`Theseus.Library.Guard.Library])
  importBarrier [`Theseus.Applications.RestoreDispatch,`Theseus.Applications.RestoreOpen] source
  importBarrier [`Theseus.Applications.RecoverOpen] [`Theseus.Applications.RestoreOpen]
  importBarrier recovery (ordered ++ earlier ++ baseProvider ++ guardBoundaries ++ invocation ++ source)
  importBarrier [`Theseus.Applications.RecoverActivated]
    [`Theseus.Applications.RecoverLifecycle,`Theseus.Applications.RecoverProvider]
  importBarrier [`Theseus.Applications.RestoreResults,`Theseus.Applications.RestoreNative]
    (earlier ++ (guardBoundaries.erase `Theseus.Applications.RestoreResults).erase `Theseus.Applications.RestoreNative)
  importBarrier [`Theseus.Applications.RestoreNative] (recovery ++ source ++
    [`Theseus.Applications.RestoreTrace,`Theseus.Applications.RecoverTrace,`Theseus.Applications.RecoverOpen])
  importBarrier [`Theseus.Applications.RecoverWitness,`Theseus.Applications.BranchWitness]
    (earlier ++ baseProvider ++ recovery ++ invocation ++ [`Theseus.Applications.RestoreResults])
  let guardBan := bounded ++ [`Theseus.Logic.RestoreClient,`Theseus.Logic.restore_via,
    `Theseus.Logic.restore_main,`Theseus.Logic.restore_client,`Theseus.Logic.restore_entries,
    `Theseus.Logic.restore_verified,`Theseus.Logic.Guard.attempt_verified,`Theseus.Logic.Guard.attempt_iris,
    `Theseus.Logic.Guard.attempt_body,`Theseus.Logic.Guard.constructor_body,`Theseus.Logic.Guard.destructor_body,
    `Theseus.Logic.restore_bump,`Theseus.Applications.Restoration.openAttempt]
  for mod in header.moduleNames, data in header.moduleData do
    let roots := data.constants.toList.map (·.name)
    if ordered.contains mod then
      audit s!"Ordered initializer rules in {mod}" roots (guardBan ++
        [`Theseus.Logic.Guard,`Theseus.Logic.restore,`Theseus.Applications,`Theseus.Trial,`Theseus.Library]) [] isolated
    if (invocation ++ publicSpec ++ recovery ++ [`Theseus.Applications.RestoreResults]).contains mod then
      audit s!"Restoration application helpers in {mod}" roots guardBan [] isolated
  let resumed := [``Framework.Resumption.Begin.increments,``Framework.Resumption.issueTwice,
    ``Framework.Resumption.recover,``Framework.Resumption.Complete.ret,
    ``Applications.Restoration.applyAttempt,``Applications.Restoration.AttemptAt,``Guard.attemptPost,
    ``Arguments.call3,``Arguments.catchInt,``Arguments.propagate,``Arguments.initInt,
    ``Arguments.jumpScope,``Arguments.bypass,``Arguments.endCaught,``Arguments.mainReturn,
    ``Triple.use,``call_frame,``start_two,``write_point,``agreement,``HasInt.transport,``Guard.event]
  let openOnly := guardBan ++ executions ++ [``Applications.Restoration.Header.implementation,
    ``Applications.Restoration.activated,``Applications.Restoration.launch,``Applications.Restoration.linked]
  audit "Original ordered initializer" [``Applications.Restoration.verify] openOnly
    (resumed ++ [``Guard.AttemptSpec,``Source.Reads.add,``Source.Reads.sub,``restore]) isolated
  audit "Launch type directly" [``Applications.Restoration.caller]
    (``Applications.Restoration.verify :: openOnly)
    (resumed ++ [``Guard.AttemptSpec,``Framework.Resumption.verified,``restore]) isolated
  for proof in [``Applications.Restoration.checked,``Applications.Restoration.sample] do
    audit "Conditional handler" [proof] (``restore :: openOnly)
      (resumed ++ [``Library.Guard.recovered,``Framework.Resumption.Complete.branch,``Source.Test.lt,
        ``Source.Reads.mul,``Source.Reads.sub,``Source.Reads.add]) isolated
  audit "Independent header operation" [``Applications.Restoration.Header.operation]
    (guardBan ++ executions ++ [``Applications.Restoration.Header.build,``Applications.Restoration.Header.release,
      ``Applications.Restoration.openActivated,``Library.Guard.recovered,``restore])
    [``Applications.Restoration.Header.Build,``Applications.Restoration.Header.Release,
     ``Applications.Restoration.Header.atExit,``Framework.Activation.Body.call,
     ``Framework.Activation.Body.raise,``Framework.Activation.Cleaning.explicit,``Guard.event] isolated
  audit "Original linked caller" [``Applications.Restoration.launch,``Applications.Restoration.launchOnce] guardBan
    [``Applications.Restoration.verify,``Applications.Restoration.activated,``closed_post] isolated
  audit "Header linked caller" [``Applications.Restoration.linked,``Applications.Restoration.observed]
    (``restore :: guardBan)
    [``Applications.Restoration.checked,``Applications.Restoration.Header.operation,
     ``Applications.Restoration.Header.guardDispose,``Framework.Construction.execute,
     ``Framework.Dispose.explicit,``Framework.Write.spec,``closed_post] isolated
  audit "Original continuation type" [``Applications.Restoration.original]
    (bounded ++ [`Theseus.Logic.RestoreClient.verify,`Theseus.Logic.restore_client])
    [``RestoreClient.purePost,``Applications.Restoration.verify] isolated
  audit "Guard and independent result witnesses" [``Applications.Restoration.launchExact,
      ``Applications.Restoration.sampleExact] []
    [``Applications.Restoration.launch,``Applications.Restoration.linked,``adequacy,
     ``restore_throw_witness,``restore_return_witness,``Applications.Restoration.onThrow,
     ``Applications.Restoration.onReturn]

private def checkSeries (bounded executions : List Name) (isolated : NameSet) : CoreM Unit := do
  let header := (← getEnv).header
  let abstractModules := header.moduleNames.toList.filter ((`Theseus.Applications.Series).isPrefixOf ·)
  let former := [`Theseus.Library.Mini.GrowRules,`Theseus.Library.Mini.ClientRules,`Theseus.Library.Mini.Client,
    `Theseus.Library.Mini.ClientSource,`Theseus.Library.Mini.ClientLink,`Theseus.Library.Mini.HistoryPair,
    `Theseus.Library.Mini.HistoryScript,`Theseus.Library.Mini.HighWater,
    `Theseus.Library.Mini.HistoryClientFrame,`Theseus.Library.Mini.HistoryClient,
    `Theseus.Library.Mini.HistorySource,`Theseus.Library.Mini.HistoryClientLink,
    `Theseus.Library.Mini.HistoryWitness,`Theseus.Library.Mini.HistoryResults]
  let prior := `Theseus.Library.Mini.HistoryRules :: former
  let forbidden := prior ++ [`Theseus.Library.Mini.Implementation,`Theseus.Library.Mini.HistoryLink,
    `Theseus.Library.Mini.Library,`Theseus.Applications.SeriesLink,`Theseus.Applications.SeriesWitness,
    `Theseus.Applications.SeriesResults]
  importBarrier abstractModules forbidden
  importBarrier [`Theseus.Applications.Series.Interface] [`Theseus.Library.Mini.HistoryProgram,`Theseus.Applications.HistoryGuard]
  -- The implementation imports HistoryRules. The closure test still
  -- excludes every predecessor script declaration from the linked terms.
  importBarrier [`Theseus.Applications.SeriesLink] (`Theseus.Applications.SeriesWitness :: former)
  importBarrier [`Theseus.Applications.SeriesWitness] (prior ++ abstractModules ++ [`Theseus.Applications.SeriesLink])
  clientBoundary [`Theseus.Applications.Series.Interface,`Theseus.Applications.Series.Public,`Theseus.Applications.SeriesLink]
  let mut roots := []
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  for mod in header.moduleNames, data in header.moduleData do
    if abstractModules.contains mod then
      roots := data.constants.toList.map (·.name) ++ roots
      for c in data.constants do fresh := fresh.insert c.name c
  -- Both sides of the import barrier generate reduction equations for
  -- public definitions. Compare the terms, including the proof bodies.
  let equations := [`Theseus.Library.Mini.History.Signal.exit.eq_1,
    `Theseus.Library.Mini.History.Signal.exit.eq_2,`Theseus.Library.Mini.History.Signal.reply.eq_1,
    `Theseus.Library.Mini.History.Signal.reply.eq_2,`Theseus.Library.Mini.History.result.eq_1,
    `Theseus.Library.Mini.History.events.eq_1,`Theseus.Library.Mini.Budget.record.eq_1]
  let mut exclude := isolated
  for mod in header.moduleNames, data in header.moduleData do
    if prior.contains mod then
      for c in data.constants do
        if equations.contains c.name then
          if let some copy := fresh[c.name]? then
            if c.type == copy.type && c.value? (allowOpaque := true) == copy.value? (allowOpaque := true) then
              continue
        exclude := exclude.insert c.name
  let blocked := bounded ++ executions ++ [``adequacy,``Library.Mini.library,
    ``Library.Mini.implementation,``Library.Mini.History.implementation]
  audit "History callers including helpers" roots blocked [] exclude
  audit "Independent generic history" [``Applications.Series.verify] blocked
    [``Library.Mini.History.Entry,``Applications.Series.runLines,``Applications.Series.observe,
     ``Applications.Series.project,``Applications.Series.operate,``Library.Mini.History.call,
     ``Library.Mini.History.normal,``Library.Mini.History.rollback,``Framework.attempted,
     ``Library.Mini.Caller.fill,``Library.Mini.Caller.Saved.captureFirst,``Library.Mini.Caller.close,
     ``Step] exclude
  for (client,source,verified,safe,witness,result) in [
      (``Applications.Series.caller,``Library.Mini.historyProgram,``Applications.Series.clientVerified,
       ``Applications.Series.clientNormal,``Applications.Series.witness,``Applications.Series.exactResult),
      (``Applications.Series.branch,``Applications.historyGuard,``Applications.Series.guardedVerified,
       ``Applications.Series.guardedNormal,``Applications.Series.guardedWitness,``Applications.Series.exactBranch)] do
    audit s!"Abstract history caller {client}" [client] blocked
      [source,``Framework.Companion.verify,``Framework.Companion.read,``Framework.ResultGuard.returnAt,
       ``Framework.Sites.collect,``Applications.Series.interface,``Applications.Series.runLines,
       ``Applications.Series.observe,``Applications.Series.finalObservation,``Library.Mini.Caller.close] exclude
    audit s!"History proof {verified}" [verified] (bounded ++ executions ++ [``adequacy,``Library.Mini.Grow.implementation])
      [client,source,``Library.Mini.implementation,``Library.Mini.History.implementation,``Header.Linked] exclude
    audit s!"History prefixes {safe}" [safe] bounded [verified,``Step,``adequacy] exclude
    audit s!"History execution {witness}" [witness] [``VerifiedMain,``adequacy,client,verified]
      [source,``Theseus.run,``initial_sound]
    audit s!"Exact history result {result}" [result] [] [verified,witness,``VerifiedMain.only]

private def checkReusing (bounded executions : List Name) (isolated : NameSet) : CoreM Unit := do
  let header := (← getEnv).header
  let inputs := [`Theseus.Applications.MiniInput,`Theseus.Applications.Reusing,
    `Theseus.Applications.ReusingInput]
  let clients := `Theseus.Applications.ReusingOpen :: inputs
  let old := [`Theseus.Library.Mini.GrowRules,`Theseus.Library.Mini.Client,`Theseus.Library.Mini.ClientRules,
    `Theseus.Library.Mini.ClientRollback,`Theseus.Library.Mini.ClientReuse,
    `Theseus.Library.Mini.ClientLink,`Theseus.Library.Mini.HistoryClient,
    `Theseus.Library.Mini.HistoryClientLink,`Theseus.Library.Mini.Witness,
    `Theseus.Library.Mini.Results]
  let hidden := [`Theseus.Library.Mini.Library,`Theseus.Library.Mini.Implementation,
    `Theseus.Library.Mini.ClientSource,`Theseus.Library.Mini.Layout,`Theseus.Library.Mini.PushRules,
    `Theseus.Library.Mini.ReserveRules,`Theseus.Library.Mini.RelocateRules,
    `Theseus.Applications.ReusingLink,`Theseus.Applications.ReusingResult]
  importBarrier clients (old ++ hidden)
  importBarrier inputs [`Theseus.Library.Mini.Program]
  importBarrier [`Theseus.Applications.ReusingLink] old
  clientBoundary [`Theseus.Applications.ReusingOpen,`Theseus.Applications.ReusingLink]
  let blocked := bounded ++ executions ++ [``adequacy,``Library.Mini.Caller.complete,
    ``Library.Mini.Caller.verify,``Library.Mini.Caller.reuseRule,``Library.Mini.Caller.rollbackRule,
    ``Library.Mini.clientVerified]
  let abstractOnly := blocked ++ [``Library.Mini.implementation,``Library.Mini.concrete,
    ``Library.Mini.library,``Library.Mini.clientEntry]
  for mod in header.moduleNames, data in header.moduleData do
    if clients.contains mod then
      audit s!"All recovery caller helpers in {mod}" (data.constants.toList.map (·.name)) abstractOnly [] isolated
  audit "Two failures before relocation" [``Applications.Reusing.verify]
    (``Library.Mini.program :: abstractOnly)
    [``Applications.Reusing.complete,``Library.Mini.Caller.enterScript,``Library.Mini.Caller.fill,
     ``Library.Mini.Caller.copyAttemptRule,``Library.Mini.Caller.moveAttemptRule,
     ``Library.Mini.Caller.aliasPush,``Library.Mini.Caller.successfulMove,``Library.Mini.Caller.reserves,
     ``Library.Mini.Caller.answerRule,``Applications.Reusing.retire,``Library.Mini.Caller.close] isolated
  audit "Imported rollback caller" [``Applications.Reusing.caller] abstractOnly
    [``Applications.Reusing.verify,``Applications.Reusing.valid,``Applications.Reusing.inspect,
     ``Framework.Sites.collect,``Library.Mini.program] isolated
  for (proof,src) in [(``Applications.Reusing.verified,``Applications.Reusing.caller),
      (``Applications.Reusing.compare,``Library.Mini.clientEntry)] do
    audit "Linked relocation" [proof] (``Library.Mini.Grow.implementation :: blocked) [src,``Applications.Reusing.verify,
      ``Library.Mini.linked,``Library.Mini.implementation] isolated
  audit "Relocation safety" [``Applications.Reusing.safe] bounded
    [``Applications.Reusing.verified,``adequacy,``Step] isolated
  audit "Relocation witness" [``Applications.Reusing.exactResult,``Applications.Reusing.rejectEarly] []
    [``Applications.Reusing.verified,``Library.Mini.witness,``VerifiedMain.only]

private def checkIntegral (bounded executions : List Name) (isolated : NameSet) : CoreM Unit := do
  let header := (← getEnv).header
  do
    let shared := [`Theseus.Framework.Integral,`Theseus.Framework.IntegralRead,
                   `Theseus.Framework.IntegralMode]
    let bodies := [`Theseus.Applications.AdvanceCode,`Theseus.Applications.AdjustCode]
    let link := [`Theseus.Applications.ConversionLink]
    let witness := [`Theseus.Applications.ConversionWitness]
    let samples := [`Theseus.Library.Integral.IncrementProgram,
                    `Theseus.Library.Integral.AdjustmentProgram]
    let previous := [`Theseus.Framework.DialogueMode,`Theseus.Applications.Seek.Fields,
                     `Theseus.Applications.SeekClient.Exit,`Theseus.Logic.Witnesses]
    importBarrier shared (previous ++ header.moduleNames.toList.filter (fun m =>
      [`Theseus.Applications,`Theseus.Library,`Theseus.Trial].any (·.isPrefixOf m)))
    importBarrier bodies (previous ++ samples ++ link ++ witness)
    importBarrier [`Theseus.Applications.AdvanceCode]
      [`Theseus.Applications.AdjustCode,`Theseus.Library.Integral.Adjustment]
    importBarrier [`Theseus.Applications.AdjustCode]
      [`Theseus.Applications.AdvanceCode,`Theseus.Library.Integral.Increment]
    importBarrier link (previous ++ witness)
    importBarrier witness (shared ++ bodies ++ link ++ previous)
    clientBoundary bodies
    let excluded := bounded ++ executions ++ [`Theseus.Framework.Dialogue.literalUnsigned,
      `Theseus.Applications.Seek,`Theseus.Library.Search]
    for mod in header.moduleNames, data in header.moduleData do
      let roots := data.constants.toList.map (·.name)
      if shared.contains mod then
        audit s!"Source integer conversions {mod}" roots
          (bounded ++ [`Theseus.Library,`Theseus.Applications,`Theseus.Trial]) [] isolated
      if (bodies ++ link).contains mod then
        audit s!"Linked integer conversions {mod}" roots excluded [] isolated
    let casts := [``Framework.Integral.Width.conversion,``Framework.Integral.Width.arithmetic_ok,
      ``Framework.Integral.Width.integralCast,``Framework.Integral.Reader.cast,
      ``Framework.Integral.Reader.binary,``Eval.cast,``Eval.binary,``convert,``arithmetic]
    audit "Unsigned stride then narrowing" [``Applications.Integral.advance] excluded
      (``Library.Integral.increment :: ``Framework.Definition.write ::
       ``Framework.Integral.Reader.scalar :: casts) isolated
    audit "Signed offset and contextual bool" [``Applications.Integral.adjust] excluded
      (``Library.Integral.adjustment :: ``Framework.Output.prove :: ``Framework.Integral.toBool ::
       ``Framework.Integral.Reader.places :: casts) isolated
    audit "Independent ABI proof links" [``Applications.Integral.referenceSpec,
        ``Applications.Integral.methodSpec] excluded
      [``Applications.Integral.advance,``Applications.Integral.adjust,``Framework.Write.spec,
       ``Applications.Integral.referenceLink,``Applications.Integral.methodLink,
       ``Library.Integral.incrementProgram,``Library.Integral.adjustmentProgram] isolated
    audit "Conversion execution examples" [``Applications.Integral.reachedMax,
        ``Applications.Integral.reachedNegative] [``wp,``Segment,`Theseus.Framework]
      [``OutcomeOf,``initial_sound,``Library.Integral.incrementProgram,``Library.Integral.adjustmentProgram]

private def checkBoundary (bounded executions : List Name) (isolated : NameSet) : CoreM Unit := do
  let header := (← getEnv).header
  let shared := [`Theseus.Framework.Boundary,`Theseus.Framework.BoundaryMode]
  let sources := [`Theseus.Applications.StopStrict,`Theseus.Applications.StopGate,
    `Theseus.Applications.StopPermitted,`Theseus.Applications.StopDeclined]
  let scripts := [`Theseus.Applications.StopProof]
  let witness := [`Theseus.Applications.StopWitness]
  let results := [`Theseus.Applications.StopExact]
  let older := [`Theseus.Applications.AbortChild,`Theseus.Applications.AbortBody,
    `Theseus.Applications.AbortExact,`Theseus.Logic.Guard,`Theseus.Logic.GuardLifecycle,
    `Theseus.LifetimeFailure,`Theseus.LifetimeResults,`Theseus.Logic.Witnesses]
  importBarrier shared (older ++ header.moduleNames.toList.filter (fun m =>
    [`Theseus.Applications,`Theseus.Library,`Theseus.Trial].any (·.isPrefixOf m)))
  importBarrier sources (older ++ shared ++ scripts ++ witness ++ results)
  importBarrier scripts (older ++ witness ++ results ++ [`Theseus.Examples])
  importBarrier witness (older ++ shared ++ scripts ++ results)
  clientBoundary scripts
  for mod in header.moduleNames, data in header.moduleData do
    let roots := data.constants.toList.map (·.name)
    if shared.contains mod then
      audit s!"Exception boundary rules {mod}" roots
        (bounded ++ [`Theseus.Library,`Theseus.Applications,`Theseus.Trial,`Theseus.Logic.Guard]) [] isolated
    if scripts.contains mod then
      audit s!"Exception boundary source {mod}" roots (bounded ++ executions) [] isolated
  let common := [``Framework.Boundary.Path.call,``Framework.Boundary.Path.raise,
    ``Framework.Boundary.Path.leave,``Framework.Boundary.Path.wp,``Framework.Boundary.Verified.main,
    ``Arguments.call1,``To.raiseInt,``Arguments.propagate,``wp,``Step]
  let stopped := [``Framework.Boundary.Path.blocked,``Framework.Boundary.barrier,
    ``Framework.Boundary.boundaryWP,``Framework.Boundary.Verified.stopped] ++ common
  let caught := [``Framework.Boundary.Path.handled,``Framework.Boundary.Returned.done,
    ``Framework.Boundary.Verified.caught,``Arguments.catchInt,``Arguments.endCaught] ++ common
  audit "Nonthrowing callee" [``Applications.Stop.strictMain] (bounded ++ executions)
    (``Applications.Stop.strict :: ``Applications.Stop.atFunction :: stopped) isolated
  audit "Nonthrowing constructor" [``Applications.Stop.gateMain] (bounded ++ executions)
    (``Applications.Stop.gate :: ``Applications.Stop.atCtor :: ``Framework.Boundary.Path.construct :: stopped) isolated
  audit "Throwing callee" [``Applications.Stop.permittedMain] (bounded ++ executions)
    (``Applications.Stop.permitted :: ``Applications.Stop.catchFunction :: caught) isolated
  audit "Throwing constructor" [``Applications.Stop.declinedMain] (bounded ++ executions)
    (``Applications.Stop.declined :: ``Applications.Stop.catchCtor :: ``Framework.Boundary.Path.construct ::
      ``Framework.Boundary.Path.abort :: ``Framework.Failure.Aborted.resume :: caught) isolated
  for (w,proof,main) in [(``Applications.Stop.strictReached,``Applications.Stop.strictExact,``Applications.Stop.strictMain),
      (``Applications.Stop.gateReached,``Applications.Stop.gateExact,``Applications.Stop.gateMain),
      (``Applications.Stop.permittedReached,``Applications.Stop.permittedExact,``Applications.Stop.permittedMain),
      (``Applications.Stop.declinedReached,``Applications.Stop.declinedExact,``Applications.Stop.declinedMain)] do
    audit s!"Independent witness {w}" [w] [``Segment,``VerifiedMain,``wp,`Theseus.Framework]
      [``OutcomeOf,``initial_sound]
    audit s!"Exact result {proof}" [proof] [] [w,main,``adequacy,``closed_post]
  audit "Refuted policies" [``Applications.Stop.outerCannotCatch,``Applications.Stop.catchCannotStop] []
    [``Applications.Stop.strictReached,``Applications.Stop.gateReached,``Applications.Stop.permittedReached,
      ``Applications.Stop.declinedReached,``VerifiedMain.outcome]

private def checkFailedConstruction (bounded executions : List Name) (isolated : NameSet) : CoreM Unit := do
  let header := (← getEnv).header
  do
    let source := [`Theseus.Library.Recovery.Child,`Theseus.Library.Recovery.Body]
    let shared := [`Theseus.Framework.FailedMembers,`Theseus.Framework.FailedScope,
      `Theseus.Framework.FailedCtor,`Theseus.Framework.FailedDispose,`Theseus.Framework.FailedMode]
    let openProofs := [`Theseus.Applications.AbortChild,`Theseus.Applications.AbortBody]
    let downstream := [`Theseus.Applications.AbortWitness,`Theseus.Applications.AbortExact]
    let earlier := [`Theseus.LifetimeFailure,`Theseus.LifetimeResults,`Theseus.LifetimeForest,
      `Theseus.Logic.Guard,`Theseus.Logic.GuardLifecycle,`Theseus.Logic.RestoreClient,
      `Theseus.Logic.RestoreVerified,`Theseus.Logic.Witnesses,`Theseus.Logic.Programs]
    importBarrier shared (earlier ++ header.moduleNames.toList.filter (fun m =>
      [`Theseus.Applications,`Theseus.Library,`Theseus.Trial].any (·.isPrefixOf m)))
    importBarrier source (shared ++ earlier ++ openProofs ++ downstream)
    importBarrier openProofs (earlier ++ downstream ++ [`Theseus.Examples])
    importBarrier [`Theseus.Applications.AbortChild]
      [`Theseus.Applications.AbortBody,`Theseus.Library.Recovery.Body]
    importBarrier [`Theseus.Applications.AbortBody]
      [`Theseus.Applications.AbortChild,`Theseus.Library.Recovery.Child]
    importBarrier [`Theseus.Applications.AbortWitness] (shared ++ earlier ++ openProofs)
    clientBoundary openProofs
    for mod in header.moduleNames, data in header.moduleData do
      let roots := data.constants.toList.map (·.name)
      if shared.contains mod then
        audit s!"Partial construction rules {mod}" roots
          (bounded ++ [`Theseus.Library,`Theseus.Applications,`Theseus.Trial,`Theseus.Logic.Guard]) [] isolated
      if openProofs.contains mod then
        audit s!"Constructor throw {mod}" roots (bounded ++ executions) [] isolated
    let core := [``Framework.Failure.Unwind.abort,``Framework.Failure.Aborted.resume,
      ``Framework.Failure.Aborted.excluded,``Framework.Failure.Pending.checked,
      ``Framework.Failure.Completed.checked,``Framework.Failure.Retire.explicit,
      ``Framework.Failure.Build.publish,``Framework.Failure.Build.raise,
      ``Framework.Failure.Build.child,``Framework.Failure.Handler.ready,
      ``Framework.Failure.Begin.borrow,``Framework.Failure.readRestored,
      ``Framework.Drain.members,``Framework.Dispose.explicit,``Arguments.catchInt,
      ``Arguments.endCaught,``Arguments.mainReturn,``Action.lift,``Action.use,``change_point,
      ``agreement,``HasInt.transport,``Eval.assign]
    audit "Failed member" [``Applications.Recovery.childFailure] (bounded ++ executions)
      (``Library.Recovery.child :: ``Framework.Failure.Pending.skip :: ``Source.Reads.add :: core) isolated
    audit "Failed constructor body" [``Applications.Recovery.bodyFailure] (bounded ++ executions)
      (``Library.Recovery.body :: ``Source.Reads.sub :: core) isolated
    audit "Independent handler witnesses" [``Applications.Recovery.childReached,
        ``Applications.Recovery.bodyReached] [``Segment,``VerifiedMain,``wp,`Theseus.Framework]
      [``OutcomeOf,``initial_sound]
    audit "Reachable handler and exclusion" [``Applications.Recovery.childExact,
        ``Applications.Recovery.bodyExact] []
      [``Applications.Recovery.childFailure,``Applications.Recovery.bodyFailure,
       ``Applications.Recovery.childReached,``Applications.Recovery.bodyReached,
       ``Framework.Failure.Verified.observed,``Framework.Failure.Verified.main,``adequacy,``closed_post]

-- Keep analytical proposals separate from proofs about physical calls.
-- In particular, immutable coordinates added for search buy no stack slots.
private def checkDiscovery (isolated : NameSet) : CoreM Unit := do
  let physical := [`Theseus.Library,`Theseus.Applications,``Theseus.run,
    `Theseus.Framework.Buffer.LoopSyntax,
    ``Framework.Buffer.Discovery.suggest,``Framework.Buffer.Discovery.readQuery,
    ``Framework.Buffer.Discovery.Space.ofScalars,``Framework.Buffer.Mutable.Flow.discoverScalars]
  let readOnly := [``Framework.Buffer.Runs.write,``Indexed.slice.update] ++ physical
  audit "Packed scalar entry" [``Framework.Buffer.Scalar.Pack.implement] readOnly
    [``Framework.Buffer.Scalar.Pack.Valid,``Framework.Buffer.Scalar.Pack.params,
     ``Framework.Buffer.Scalar.implement,``Framework.Buffer.Scalar.bindAll] isolated
  audit "Packed scalar observations and bounds"
    [``Framework.Buffer.Scalar.Pack.premises,``Framework.Buffer.Scalar.Pack.bounds]
    (``Framework.Buffer.Scalar.implement :: readOnly)
    [``Framework.Buffer.Scalar.Pack.values,``Framework.Buffer.Scalar.Pack.Role.value,
     ``Framework.Buffer.Scalar.Pack.FitsInput] isolated
  audit "Affine proposals with immutable coordinates"
    [``Framework.Buffer.Discovery.Space.ofScalars,``Framework.Buffer.Discovery.suggest]
    [``Framework.Buffer.Scalar.implement,``Framework.Buffer.Mutable.implement,
     ``Framework.Buffer.Runs.discover]
    [``Framework.Buffer.Mutable.Flow.Plan.scalarIds,``Framework.Buffer.Discovery.Space.classify,
     ``Framework.Buffer.Discovery.Space.edges,``Framework.Buffer.Discovery.Space.initialBounds] isolated
  for (finiteName, indexedName, ruleName) in
      [(``Framework.Buffer.Scalar.Run.localInt, ``Framework.Buffer.Runs.localInt, ``Framework.Buffer.Frame.initialize),
       (``Framework.Buffer.Scalar.Run.localWrite, ``Framework.Buffer.Runs.localWrite, ``Framework.Buffer.Frame.modify),
       (``Framework.Buffer.Scalar.Run.increase, ``Framework.Buffer.Runs.increase, ``Framework.Buffer.Frame.modify),
       (``Framework.Buffer.Scalar.Run.branch, ``Framework.Buffer.Runs.branch, ``Framework.Buffer.branchTo)] do
    audit s!"Finite rule {finiteName}" [finiteName] readOnly [ruleName] isolated
    audit s!"Indexed rule {indexedName}" [indexedName] readOnly [ruleName] isolated
  audit "Natural rank loop" [``Framework.Buffer.Runs.loop]
    (``Framework.Buffer.Runs.discover :: physical)
    [``Framework.Buffer.Runs.iterate,``Nat.strongRecOn] isolated
  audit "Well-founded physical loop" [``Framework.Buffer.Runs.discover] physical
    [``Framework.Buffer.Runs.iterate,``Framework.Buffer.Holds.values,``Indexed.inspect,``To.choose,
     ``Framework.Buffer.Discovery.rank,``WellFounded.induction] isolated
  audit "Mutable call and return" [``Framework.Buffer.Mutable.implement] physical
    [``Framework.Buffer.wp_call_args,``Framework.Buffer.Mutable.invoke,
     ``Framework.Buffer.Scalar.bindAll,``Framework.Buffer.Mutable.Body.finish,
     ``Framework.Buffer.Scalar.enterBound,``Framework.Buffer.Frame.returnTo,
     ``Framework.Buffer.Frame.restore,``Framework.Buffer.Frame.visible] isolated
  audit "Determined update and prefix frame"
    [``Framework.Buffer.Mutable.Contract.project,``Framework.Buffer.Contract.onPrefix]
    (``Framework.Buffer.Mutable.implement :: physical)
    [``Framework.Buffer.Mutable.Contract,``Framework.Buffer.Contract,
     ``Indexed.Range.sub,``Indexed.slice.split,``Indexed.slice.join] isolated
  audit "Allocation-independent empty call" [``Framework.Buffer.Mutable.emptyOfBody]
    (``Framework.Buffer.Mutable.implement :: readOnly)
    [``Framework.Buffer.Mutable.invoke,``Framework.Buffer.Mutable.EmptyBody.finish,
     ``Framework.Buffer.Scalar.Body.finish,``Framework.Buffer.Frame.leave] isolated
  audit "Nullable caller" [``Framework.Buffer.Mutable.Nullable.call]
    (``Framework.Buffer.Mutable.emptyOfBody :: ``Framework.Buffer.Mutable.implement :: physical)
    [``Framework.Buffer.Mutable.Nullable.empty,``Framework.Buffer.Mutable.Nullable.allocated,
     ``Framework.Buffer.wp_call_args,``Framework.Buffer.Frame.restore,
     ``Framework.Buffer.Frame.visible] isolated

-- The combined regression command elaborates several hundred independent checks.
-- Keep the import walk separate from the large term audit. The
-- list-specific checks below reuse the same pair-rule exclusions.
private def frameworkImports (shared : List Name) : CoreM (List Name) := do
  let header := (← getEnv).header
  let applications := header.moduleNames.toList.filter fun m =>
    [`Theseus.Library, `Theseus.Trial, `Theseus.Applications].any (·.isPrefixOf m)
  let examples := [`Theseus.Logic.Programs, `Theseus.Logic.ReferenceSteps,
    `Theseus.Logic.Bump, `Theseus.Logic.PrefixBump, `Theseus.Logic.Link,
    `Theseus.Logic.Tutorial, `Theseus.Logic.Results, `Theseus.Logic.Witnesses,
    `Theseus.Logic.GuardModel, `Theseus.Logic.CounterModel, `Theseus.Logic.CounterMethods]
  -- These modules only reuse generic concurrency rules and automatic
  -- storage judgments. No example operation, scheduler or worker proofs.
  let pointerRules := [`Theseus.Framework.MemberSlot,`Theseus.Framework.MethodBody,
    `Theseus.Framework.Disposal,`Theseus.Framework.FieldSteps,
    `Theseus.Framework.FieldMode,`Theseus.Framework.FieldEffect,
    `Theseus.Framework.StackExtension,`Theseus.Framework.NestedCall,
    `Theseus.Framework.InMethod,`Theseus.Framework.RootComparison,
    `Theseus.Framework.NestedMode,`Theseus.Framework.Expired,
    `Theseus.Framework.Discharge,`Theseus.Framework.Destination,
    `Theseus.Framework.Placement,`Theseus.Framework.Publication,
    `Theseus.Framework.MemberInitializer,`Theseus.Framework.PublishMode]
  let pointerSupport := [`Theseus.Library.Method,`Theseus.Library.Direct,
    `Theseus.Library.PointerLocal,`Theseus.Library.StableLocal,
    `Theseus.Library.Comparison,`Theseus.Library.Padding,
    `Theseus.Library.OneField,`Theseus.Library.Dynamic.Delete,
    `Theseus.Library.Dynamic.Storage]
  importBarrier pointerRules (applications.filter (!pointerSupport.contains ·) ++ examples)
  let pool := [`Theseus.Framework.Critical,`Theseus.Framework.Parallel,`Theseus.Framework.Scheduled]
  let protocols := [`Theseus.Library.Concurrent.Protocol,`Theseus.Library.Concurrent.Contract,
    `Theseus.Library.Concurrent.Machine,`Theseus.Library.Concurrent.Race,
    `Theseus.Library.Queue.ClientArray,`Theseus.Library.Reverse.ClientArray]
  let members := [`Theseus.Framework.GuardedMethod,`Theseus.Framework.GuardedMode,
    `Theseus.Framework.MethodRefinement,`Theseus.Framework.Method,`Theseus.Framework.ReceiverField]
  let arrayInfrastructure := [`Theseus.Framework.RangeLocals,`Theseus.Framework.RangeReads,
    `Theseus.Framework.RangeClient,`Theseus.Framework.RangeClientMode]
  let scopedMethods := [`Theseus.Framework.MethodBlock]
  let scopedExtras := [`Theseus.Framework.LastPointer,`Theseus.Framework.SilentMethod,
    `Theseus.Framework.GuardedLocal,`Theseus.Framework.FinalCall]
  let borrowed := [
    `Theseus.Framework.Dialogue,`Theseus.Framework.DialogueTests,`Theseus.Framework.DialogueMode,
    `Theseus.Framework.Borrowed,`Theseus.Framework.BorrowedState,
    `Theseus.Framework.BorrowedMove,`Theseus.Framework.BorrowedSweep,
    `Theseus.Framework.BorrowedExit,`Theseus.Framework.BorrowedStart,
    `Theseus.Framework.BorrowedBirth,`Theseus.Framework.BorrowedEffects,
    `Theseus.Framework.BorrowedCalls,`Theseus.Framework.BorrowedMode]
  let borrowedSupport := [`Theseus.Library.Queue.ClientArray,`Theseus.Library.Reverse.ClientArray,
    `Theseus.Library.ScalarExit,`Theseus.Library.Dynamic.Storage]
  importBarrier borrowed (applications.filter (!borrowedSupport.contains ·) ++ examples)
  let pairs := [`Theseus.Framework.PairStorage,`Theseus.Framework.PairLaunch,
    `Theseus.Framework.PairFields,`Theseus.Framework.PairTransfer,`Theseus.Framework.PairSelect]
  let lexical := header.moduleNames.toList.filter fun m =>
    (`Theseus.Framework.Automatic).isPrefixOf m
  let lexicalRules := [`Theseus.Library.Catch,`Theseus.Library.Dynamic.Array,
    `Theseus.Library.Dynamic.Bounds,`Theseus.Library.Dynamic.Delete,`Theseus.Library.Dynamic.New,
    `Theseus.Library.Dynamic.Ownership,`Theseus.Library.Dynamic.Rollback,`Theseus.Library.Dynamic.Rules,
    `Theseus.Library.Dynamic.Storage,`Theseus.Library.Reverse.ClientArray]
  let integers := [`Theseus.Framework.Automatic.Scalar,`Theseus.Framework.Automatic.Deferred,
    `Theseus.Framework.Automatic.Together,
    `Theseus.Framework.Automatic.Series,
    `Theseus.Framework.Automatic.PublicClass,`Theseus.Framework.Automatic.Restriction,
    `Theseus.Framework.Automatic.ScalarMode]
  importBarrier (lexical.filter (!integers.contains ·)) (applications.filter (!lexicalRules.contains ·) ++ examples)
  let extra := lexicalRules ++ [`Theseus.Library.Queue.ClientArray,`Theseus.Library.ScalarExit]
  importBarrier integers (applications.filter (!extra.contains ·) ++ examples)
  let reviewed ← reviewedImports examples
  let special := reviewed ++ lexical ++ pairs ++ [`Theseus.Framework.AllocatingMethod] ++ borrowed ++ scopedExtras ++ pointerRules ++ [`Theseus.Framework.PairConstructor] ++ scopedMethods ++ members ++ pool ++ arrayInfrastructure ++ [`Theseus.Framework.ParallelResult]
  importBarrier (shared.filter (!special.contains ·)) (applications ++ examples)
  -- Reverse.ClientArray consists of generic automatic storage rules.
  importBarrier arrayInfrastructure ((applications.erase `Theseus.Library.Reverse.ClientArray) ++ examples)
  importBarrier pool (applications.filter (!protocols.contains ·) ++ examples)
  let adequacyModules := protocols ++ [`Theseus.Library.Concurrent.Adequacy,
    `Theseus.Library.Concurrent.Boundary,`Theseus.Library.Concurrent.Invariant,
    `Theseus.Library.Concurrent.Lock,`Theseus.Library.Concurrent.MachineRace,
    `Theseus.Library.Concurrent.Preservation,`Theseus.Library.Concurrent.Progress,
    `Theseus.Library.Concurrent.RaceHB,`Theseus.Library.Concurrent.Recovery,`Theseus.Library.Concurrent.WP]
  importBarrier [`Theseus.Framework.ParallelResult] (applications.filter (!adequacyModules.contains ·) ++ examples)
  -- Only these two generic library modules provide the direct receiver and
  -- argument binding rules. Neither imports a library implementation.
  let direct := [`Theseus.Library.Method, `Theseus.Library.Direct]
  let localStorage := [`Theseus.Library.Method,`Theseus.Library.StableLocal,`Theseus.Library.PointerLocal]
  let extraStorage := localStorage ++ [`Theseus.Library.Padding,`Theseus.Library.OneField,
    `Theseus.Library.Direct]
  importBarrier scopedExtras (applications.filter (!extraStorage.contains ·) ++ examples)
  importBarrier scopedMethods (applications.filter (!localStorage.contains ·) ++ examples)
  importBarrier [`Theseus.Framework.AllocatingMethod] (applications.filter (!localStorage.contains ·) ++ examples)
  importBarrier pairs (applications.filter
    (![`Theseus.Library.Method,`Theseus.Library.Initializer].contains ·) ++ examples)
  importBarrier [`Theseus.Framework.PairConstructor]
    ((applications.erase `Theseus.Library.Initializer).filter (!direct.contains ·) ++ examples)
  importBarrier members (applications.filter (!direct.contains ·) ++ examples)
  return pairs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 50000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let (universal, isolated) ← modules
  let header := (← getEnv).header
  let shared := header.moduleNames.toList.filter fun m => (`Theseus.Framework).isPrefixOf m
  let pairs ← frameworkImports shared
  importBarrier [`Theseus.Logic.SegmentSound, `Theseus.Logic.Arguments, `Theseus.Logic.ManyRules]
    [`Theseus.CoreRules, `Theseus.Ledger, `Theseus.Explore, `Theseus.Traversal,
     `Theseus.MemberRollback]
  importBarrier [`Theseus.Applications.RestoreCleanup]
    [`Theseus.Logic.GuardLifecycle,`Theseus.Logic.Guard,`Theseus.Logic.GuardLink,
     `Theseus.Logic.GuardIris,`Theseus.Logic.GuardActions,`Theseus.Logic.RestoreVerified]
  importBarrier [`Theseus.Applications.Award, `Theseus.Applications.Penalty]
    [`Theseus.Library.Tutorial.Body, `Theseus.Library.Tutorial.Client,
     `Theseus.Trial.Client, `Theseus.Trial.Witness, `Theseus.Logic.Programs]
  let increments := [`Theseus.Applications.Increment, `Theseus.Applications.IncrementAdapter,
    `Theseus.Applications.Prefix]
  let previous := [`Theseus.Logic.Bump, `Theseus.Logic.PrefixBump, `Theseus.Logic.Link,
    `Theseus.Logic.ReferenceSteps, `Theseus.Logic.ReferenceLink,
    `Theseus.Logic.Results, `Theseus.Logic.Witnesses]
  importBarrier increments (`Theseus.Logic.Reference :: previous)
  importBarrier [`Theseus.Applications.IncrementLink] previous
  let directClients := [`Theseus.Applications.ReferenceDirect, `Theseus.Applications.SignedDirect,
    `Theseus.Applications.DialDirect]
  let scalarClients := directClients ++ [`Theseus.Applications.ReferenceClient, `Theseus.Applications.ReferenceClientAdapter,
    `Theseus.Applications.AwardClient, `Theseus.Applications.PenaltyClient, `Theseus.Applications.DialClient,
    `Theseus.Applications.SignedClient]
  clientBoundary scalarClients
  let legacyScalar := previous ++ [`Theseus.Logic.Reference, `Theseus.Trial.Dial.Client,
    `Theseus.Trial.Dial.Witness, `Theseus.Trial.Client, `Theseus.Trial.Witness,
    `Theseus.Library.Tutorial.Body, `Theseus.Library.Tutorial.Client, `Theseus.Library.Tutorial.Link,
    `Theseus.Library.Tutorial.Witness, `Theseus.Applications.SignedWitness,
    `Theseus.Applications.IncrementLink, `Theseus.Applications.ClientResults,
    `Theseus.Applications.DirectResults]
  let scalarBodies := increments ++ [`Theseus.Applications.Award, `Theseus.Applications.Penalty,
    `Theseus.Applications.Dial, `Theseus.Applications.Signed,
    `Theseus.Applications.DialWrite, `Theseus.Applications.SignedWrite]
  let scalarLinks := [`Theseus.Applications.ClientLinks, `Theseus.Applications.DirectLinks]
  importBarrier scalarClients (legacyScalar ++ scalarBodies ++ scalarLinks)
  importBarrier scalarBodies (legacyScalar ++ scalarClients ++ scalarLinks)
  importBarrier scalarLinks legacyScalar
  importBarrier directClients (scalarClients.filter (!directClients.contains ·))
  importBarrier [`Theseus.Applications.DirectLinks, `Theseus.Applications.DialWrite,
    `Theseus.Applications.SignedWrite] [`Theseus.Applications.ClientLinks, `Theseus.Applications.Dial,
    `Theseus.Applications.Signed, `Theseus.Applications.ReferenceClientAdapter]
  let clients := [`Theseus.Library.Tutorial.Client,`Theseus.Library.Mini.Client,
    `Theseus.Library.Mini.HistoryClient,`Theseus.Library.Concurrent.CellClient,
    `Theseus.Library.Concurrent.FifoClient,
    `Theseus.Library.Search.Client,`Theseus.Library.Ring.Client,`Theseus.Library.IntList.Client,`Theseus.Library.Unique.Client,`Theseus.Library.Dynamic.Client,`Theseus.Library.Queue.ClientA,`Theseus.Library.Queue.ClientB,
    `Theseus.Library.Reverse.Client,`Theseus.Logic.LoopClient,`Theseus.Logic.CounterClient,
    `Theseus.Logic.Reference,`Theseus.Logic.Tutorial,`Theseus.Trial.Client,`Theseus.Trial.Tariff.Client,
    `Theseus.Trial.Dial.Client]
  clientBoundary (`Theseus.Logic.CounterMain :: `Theseus.Logic.RestoreClient :: clients)
  importBarrier [`Theseus.Logic,`Theseus.Logic.LoopClient,`Theseus.Trial.Client,`Theseus.Trial.Tariff.Client,
    `Theseus.Trial.Dial.Client]
    [`Theseus.Logic.Programs,`Theseus.Logic.ManyInstance,`Theseus.Logic.ReferenceSteps,
     `Theseus.Logic.GuardSpec,`Theseus.Logic.GuardModel]
  importBarrier [`Theseus.Logic] [`Theseus.Trial.Program,`Theseus.Trial.Tariff.Program,`Theseus.Trial.Dial.Program]
  importBarrier [`Theseus.Logic.CounterMain]
    [`Theseus.Logic.CounterClient,`Theseus.Logic.CounterMethods,`Theseus.Logic.CounterConstructor,
     `Theseus.Logic.Witnesses,`Theseus.Logic.Results]
  importBarrier (`Theseus.Logic :: `Theseus.Logic.RestoreClient :: clients)
    [`Theseus.Logic.Bump,`Theseus.Logic.PrefixBump,`Theseus.Logic.Many,`Theseus.Logic.Link,`Theseus.Logic.LoopLink,
     `Theseus.Logic.CounterModel,`Theseus.Logic.GuardLifecycle,`Theseus.Logic.GuardActions,
     `Theseus.Logic.Witnesses,`Theseus.Logic.RestoreResults,`Theseus.Logic.Results,`Theseus.Trial.Witness,`Theseus.Trial.Tariff.Witness,
    `Theseus.Trial.Dial.Witness]
  importBarrier [`Theseus.Trial.Dial.Client]
    [`Theseus.Trial.Tariff.Client,`Theseus.Trial.Tariff.Program]
  importBarrier [`Theseus.Trial.Tariff.Client, `Theseus.Trial.Dial.Client]
    [`Theseus.Trial.Client,`Theseus.Trial.Program,`Theseus.Trial.Witness]
  importBarrier [`Theseus.Library.Ring.Client]
    [`Theseus.Library.Ring.Library,`Theseus.Library.Ring.Window,`Theseus.Library.Ring.Weighted,
     `Theseus.Library.Ring.Operations,`Theseus.Library.Ring.PushRule,`Theseus.Library.Ring.PopRule,
     `Theseus.Library.Ring.Representation,`Theseus.Library.Ring.Layout]
  importBarrier [`Theseus.Library.Mini.Create,`Theseus.Library.Mini.NoGrowth,`Theseus.Library.Mini.TrackedAPI]
    [`Theseus.Library.Mini.Creator,`Theseus.Library.Mini.NoGrowSteps,`Theseus.Library.Mini.TrackedRule,
     `Theseus.Library.Mini.Library,`Theseus.Library.Mini.Program,`Theseus.Library.Mini.Layout]
  importBarrier [`Theseus.Library.Mini.TrackedCreate,`Theseus.Library.Mini.RemoveAPI]
    [`Theseus.Library.Mini.TrackedCreator,`Theseus.Library.Mini.RemoveRules,
     `Theseus.Library.Mini.Library,`Theseus.Library.Mini.Program,`Theseus.Library.Mini.Layout]
  importBarrier [`Theseus.Library.Search.Contract]
    [`Theseus.Library.Search.Library,`Theseus.Library.Search.Implementation,`Theseus.Library.Search.Syntax,
     `Theseus.Library.Search.Raw,`Theseus.Library.Search.Objects,`Theseus.Library.Search.Links]
  importBarrier [`Theseus.Library.Mini.AppendAPI,`Theseus.Library.Mini.DestroyAPI]
    [`Theseus.Library.Mini.AppendRules,`Theseus.Library.Mini.AppendSuccess,`Theseus.Library.Mini.DestroyRules,
     `Theseus.Library.Mini.Library,`Theseus.Library.Mini.Program,`Theseus.Library.Mini.Layout]
  importBarrier [`Theseus.Library.Ring.LiteralPush]
    [`Theseus.Library.Ring.Constructor,`Theseus.Library.Ring.Concrete,`Theseus.Library.Ring.CallerSites,
     `Theseus.Library.Ring.Borrow,`Theseus.Library.Ring.Destruction,`Theseus.Library.Ring.Operations,
     `Theseus.Library.Ring.Library,`Theseus.Library.Ring.Window,`Theseus.Library.Ring.Weighted]
  importBarrier [`Theseus.Library.Search.Client]
    [`Theseus.Library.Search.Library,`Theseus.Library.Search.Implementation,`Theseus.Library.Search.Syntax,
     `Theseus.Library.Search.Raw,`Theseus.Library.Search.Objects,`Theseus.Library.Search.Links,
     `Theseus.Library.Search.Link,`Theseus.Library.Search.Witness,`Theseus.Library.Search.Results]
  importBarrier [`Theseus.Library.Mini.GrowthAPI,`Theseus.Library.Mini.MoveAPI]
    [`Theseus.Library.Mini.GrowthRules,`Theseus.Library.Mini.MoveRules,`Theseus.Library.Mini.AssignRules,
     `Theseus.Library.Mini.Library,`Theseus.Library.Mini.Program,`Theseus.Library.Mini.Layout]
  importBarrier [`Theseus.Library.Ring.IteratorContract]
    [`Theseus.Library.Ring.Iterator,`Theseus.Library.Ring.IteratorRules,`Theseus.Library.Ring.Library]
  importBarrier [`Theseus.Library.Mini.ClientStart,`Theseus.Library.Mini.ClientTests,
                 `Theseus.Library.Mini.ClientSave,`Theseus.Library.Mini.RelocateAPI]
    [`Theseus.Library.Mini.PushRules,`Theseus.Library.Mini.ReserveRules,`Theseus.Library.Mini.RelocateRules,
     `Theseus.Library.Mini.CounterRules,`Theseus.Library.Mini.LocalRules,`Theseus.Library.Mini.ClientSource,
     `Theseus.Library.Mini.Library,`Theseus.Library.Mini.Program,`Theseus.Library.Mini.Layout]
  importBarrier [`Theseus.Library.Mini.GrowAPI,`Theseus.Library.Mini.TrackedMoveAPI]
    [`Theseus.Library.Mini.GrowRules,`Theseus.Library.Mini.GrowRun,`Theseus.Library.Mini.TrackedMoveRules,
     `Theseus.Library.Mini.Library,`Theseus.Library.Mini.Program,`Theseus.Library.Mini.Layout]
  importBarrier [`Theseus.Library.Ring.Client,`Theseus.Library.Ring.History,`Theseus.Library.Ring.MixedHistory,`Theseus.Library.Ring.MixedSources]
    [`Theseus.Library.Ring.EndRule,`Theseus.Library.Ring.Concrete,`Theseus.Library.Ring.CallerSites,
     `Theseus.Library.Ring.Borrow,`Theseus.Library.Ring.Destruction,`Theseus.Library.Ring.Implementation,
     `Theseus.Library.Ring.Library,`Theseus.Library.Ring.Window,`Theseus.Library.Ring.Weighted]
  importBarrier [`Theseus.Library.RefArray.Client,`Theseus.Library.RefArray.Model]
    [`Theseus.Library.RefArray.Library,`Theseus.Library.RefArray.Syntax,`Theseus.Library.RefArray.Translation,
     `Theseus.Library.RefArray.Methods,`Theseus.Library.RefArray.Elements,`Theseus.Library.RefArray.Numbers,
     `Theseus.Library.RefArray.Objects,`Theseus.Library.RefArray.Witness]
  importBarrier [`Theseus.Library.Mini.Read,`Theseus.Library.Mini.PlanAPI]
    [`Theseus.Library.Mini.Library,`Theseus.Library.Mini.Program,`Theseus.Library.Mini.PlanRules,
     `Theseus.Library.Mini.Observers,`Theseus.Library.Mini.Layout,`Theseus.Library.Mini.Ownership]
  importBarrier [`Theseus.Library.Tutorial.Client]
    [`Theseus.Library.Tutorial.Program,`Theseus.Library.Tutorial.More,`Theseus.Library.Tutorial.Library,
     `Theseus.Library.Tutorial.Body,`Theseus.Library.Tutorial.Link,`Theseus.Library.Tutorial.Witness]
  importBarrier [`Theseus.Library.Mini.Client,`Theseus.Library.Mini.HistoryClient,
                 `Theseus.Library.Mini.HistoryExchange,`Theseus.Library.Mini.FailureObserved]
    [`Theseus.Library.Mini.Program,`Theseus.Library.Mini.ClientSource,`Theseus.Library.Mini.HistoryProgram,
     `Theseus.Library.Mini.HistorySource,`Theseus.Library.Mini.HistoryLink,`Theseus.Library.Mini.Implementation,
     `Theseus.Library.Mini.Library,`Theseus.Library.Mini.Layout,`Theseus.Library.Mini.PushRules,
     `Theseus.Library.Mini.ReserveRules,`Theseus.Library.Mini.RelocateRules,`Theseus.Library.Mini.CounterRules]
  importBarrier [`Theseus.Library.Concurrent.CellClient,`Theseus.Library.Concurrent.FifoClient,
                 `Theseus.Library.Concurrent.Adequacy,`Theseus.Library.Concurrent.Recovery,
                 `Theseus.Library.Concurrent.FifoExtract,`Theseus.Library.Concurrent.FifoCleanup]
    [`Theseus.Library.Concurrent.CellBody,`Theseus.Library.Concurrent.CellProgram,
     `Theseus.Library.Concurrent.CellWitness,`Theseus.Library.Concurrent.Program,
     `Theseus.Library.Concurrent.FifoLink,`Theseus.Library.Concurrent.Scheduler,
     `Theseus.Library.Queue.Library,`Theseus.Library.Queue.Implementation,`Theseus.Library.Queue.Methods]
  let bounded := [`Theseus.coalesce,`Theseus.Coalesce,`Theseus.StateMatch,``AllocationTrace.record,``Theseus.run, ``Theseus.traverse, ``Theseus.explore, ``Theseus.Steps,
    `Theseus.RollbackTrace.record, `Theseus.CoreLife.ground, `Theseus.CoreLife.Accepted,
    `Theseus.CoreLife.Examples, `Theseus.Fixture, `Theseus.Lifetime, `Theseus.Examples,
    `Theseus.TraceCheck, `Theseus.RollbackCheck]
  let executions := [``Reaches, ``OutcomeOf, ``RollbackTrace.Walk, `Theseus.Ledger.Walk]
  let oldCellModules := [`Theseus.Library.Concurrent.CellBody,`Theseus.Library.Concurrent.CellClient,
    `Theseus.Library.Concurrent.CellLink,`Theseus.Library.Concurrent.CellMethod,
    `Theseus.Library.Concurrent.CellRules,`Theseus.Library.Concurrent.CellSafety,
    `Theseus.Library.Concurrent.CellWitness,`Theseus.Library.Concurrent.CellResults]
  let protectedClients := [`Theseus.Applications.CellClient,`Theseus.Applications.CellProgram,
    `Theseus.Applications.StrideRuntime,`Theseus.Applications.StrideClient]
  let protectedBodies := [`Theseus.Applications.CellImplementation,`Theseus.Applications.StrideImplementation]
  let protectedLinks := [`Theseus.Applications.CellNativeLink,`Theseus.Applications.StrideLink]
  let protectedAPI := [`Theseus.Applications.CellContract,`Theseus.Applications.StrideContract]
  let protectedCompat := [`Theseus.Applications.CellCompat,`Theseus.Applications.CellLink]
  let protectedHeaders := [`Theseus.Library.Concurrent.CellLibrary,`Theseus.Applications.StrideHeader]
  let protectedPrograms := [`Theseus.Library.Concurrent.CellProgram,`Theseus.Applications.StrideProgram]
  let priorPool := oldCellModules ++ [`Theseus.Library.Concurrent.CellSyntax,
    `Theseus.Library.Concurrent.CellEntry,`Theseus.Library.Concurrent.Scheduler,
    `Theseus.Library.Concurrent.ScheduleWorkers]
  importBarrier protectedCompat oldCellModules
  importBarrier protectedLinks priorPool
  importBarrier protectedAPI (priorPool ++ protectedHeaders ++ protectedPrograms)
  importBarrier protectedBodies (priorPool ++ protectedClients ++ protectedPrograms)
  importBarrier protectedClients (priorPool ++ protectedBodies ++ protectedHeaders)
  clientBoundary (protectedAPI ++ protectedBodies ++ protectedClients ++ protectedCompat ++ protectedLinks)
  let mut oldCell := bounded ++ executions
  for mod in header.moduleNames, data in header.moduleData do
    if oldCellModules.contains mod then
      oldCell := data.constants.foldl (fun seen c => c.name :: seen) oldCell
  for mod in header.moduleNames, data in header.moduleData do
    if (protectedAPI ++ protectedBodies ++ protectedClients ++ protectedCompat ++ protectedLinks).contains mod then
      audit s!"Independent protected helper {mod}" (data.constants.toList.map (·.name)) oldCell [] isolated
  let bodyBan := oldCell ++ [``Library.Concurrent.Cell.program,``Applications.Stride.program]
  let callerBan := oldCell ++ [``Applications.Protected.implementation,``Applications.Stride.implementation,
    ``Library.Concurrent.Cell.library,``Applications.Stride.library]
  audit "Open protected scalar interface" [``Applications.Protected.method,``Applications.Protected.verify]
    (callerBan ++ bodyBan) [``Framework.Scoped.method,``Framework.Scoped.verify,``Indexed.write,
     ``Framework.Scoped.Invocation.run,``Framework.Scoped.init,``Framework.Scoped.cleanup] isolated
  audit "Protected compatibility" [``Applications.Protected.verified] oldCell
    [``Applications.Protected.verify,``Applications.Protected.implementation,``Library.Concurrent.Cell.entry] isolated
  for (impl,lib,action,call,src,link) in [
      (``Applications.Protected.implementation,``Library.Concurrent.Cell.library,``Source.Updates.inc,
       ``Applications.Protected.Native.caller,``Library.Concurrent.Cell.program,``Applications.Protected.Native.verified),
      (``Applications.Stride.implementation,``Applications.Stride.library,``Source.Updates.assign,
       ``Applications.Stride.caller,``Applications.Stride.program,``Applications.Stride.verified)] do
    audit s!"Protected body {impl}" [impl] bodyBan [lib,action,``Framework.Definition.operation,
      ``Framework.Definition.link,``Source.Body.invoke,``Source.Body.branch,``Step] isolated
    audit s!"Protected client {call}" [call] callerBan
      [src,``Framework.Scoped.Entry,``Framework.Scoped.Checked.prove,``Framework.Scoped.method,
       ``Framework.Scoped.linear,``Framework.Scoped.init,``Framework.Scoped.cleanup,``Indexed.retire_array] isolated
    audit s!"Protected link {link}" [link] oldCell [impl,call,``Header.Linked] isolated
  let workerWitnesses := [`Theseus.Applications.ScopedWitness,`Theseus.Applications.CellWitness]
  let workerSafety := [`Theseus.Applications.WorkerSafety,`Theseus.Applications.CellSafety]
  importBarrier workerSafety (oldCellModules ++ workerWitnesses ++ [`Theseus.Library.Concurrent.Scheduler])
  importBarrier workerWitnesses
    (oldCellModules ++ protectedBodies ++ protectedLinks ++ workerSafety ++ [`Theseus.Applications.CellClient,
     `Theseus.Applications.StrideClient,`Theseus.Applications.CellLink,`Theseus.Applications.CellCompat])
  importBarrier [`Theseus.Applications.ScopedResults] oldCellModules
  let noPrevious := oldCell.filter (!executions.contains ·)
  for (name,link) in [(``Applications.Protected.checked,``Applications.Protected.verified),
      (``Applications.Protected.Native.safe,``Applications.Protected.Native.verified),
      (``Applications.Stride.safe,``Applications.Stride.verified)] do
    audit s!"Protected safety and teardown {name}" [name] noPrevious
      [link,``Framework.Scoped.progress,``Framework.Scoped.afterJoins,``Framework.Scoped.teardown,
       ``Library.Concurrent.Verified.adequacy,``Library.Concurrent.Verified.prefix,
       ``Library.Concurrent.Verified.recover,``Library.Concurrent.Path.raceFree] isolated
  let noProofs := noPrevious ++ [``Library.Concurrent.Verified,``Framework.Operation,``adequacy]
  for overlap in [``Applications.Overlap.increment,``Applications.Overlap.three,
      ``Applications.Protected.Witness.reaches] do
    audit s!"Protected overlap {overlap}" [overlap] noProofs [``Library.Concurrent.Scheduler.run]
  audit "Blocked worker" [``Applications.Protected.Witness.blocked] noProofs
    [``Library.Concurrent.Scheduler.grant,``Library.Concurrent.Tick.instruction]
  for (result,safe,witness) in [
      (``Applications.Protected.Native.exactResult,``Applications.Protected.Native.safe,``Applications.Overlap.increment),
      (``Applications.Stride.exactResult,``Applications.Stride.safe,``Applications.Overlap.three),
      (``Applications.Protected.exactResult,``Applications.Protected.checked,``Applications.Protected.Witness.reaches)] do
    audit s!"Protected outcomes {result}" [result] noPrevious [safe,witness]
  audit "Wrong release order" [``Applications.Stride.reject_order] noPrevious [``Applications.Stride.safe] isolated
  audit "Wrong protected response" [``Applications.Stride.reject_wrong]
    (``Applications.Stride.verified :: noPrevious) [``Applications.Overlap.three,``Library.Concurrent.Verified.outcome]
  let rangeOld := [`Theseus.Library.Reverse.Body,`Theseus.Library.Reverse.Call,
    `Theseus.Library.Reverse.Expressions,`Theseus.Library.Reverse.Memory,`Theseus.Library.Reverse.Local,
    `Theseus.Library.Reverse.Steps,`Theseus.Library.Reverse.Link,`Theseus.Library.Reverse.Results]
  let rangeBodies := [`Theseus.Applications.Reverse,`Theseus.Applications.ReverseNative,
    `Theseus.Applications.ReverseCompat]
  let rangeClients := header.moduleNames.toList.filter fun m =>
    m.toString.startsWith "Theseus.Library.Reverse.Client"
  importBarrier rangeBodies (rangeOld ++ rangeClients ++ [`Theseus.Library.Reverse.Witness,
    `Theseus.Library.Reverse.Instance,`Theseus.Applications.ReverseLink,`Theseus.Applications.ReverseResults])
  importBarrier [`Theseus.Applications.ReverseNative]
    [`Theseus.Library.Reverse.Syntax,`Theseus.Applications.ReverseCompat]
  importBarrier [`Theseus.Applications.ReverseCompat]
    [`Theseus.Applications.ReverseNative,`Theseus.Library.Reverse.Program]
  importBarrier [`Theseus.Applications.ReverseLink] (`Theseus.Library.Reverse.Witness :: rangeOld)
  importBarrier [`Theseus.Applications.ReverseResults] rangeOld
  let priorRange := bounded ++ executions ++ [``Library.Reverse.implementation,
    ``Library.Reverse.spec,``Library.Reverse.verified,`Theseus.Library.Reverse.Client]
  for mod in header.moduleNames, data in header.moduleData do
    if rangeBodies.contains mod then
      audit s!"Range helpers in {mod}" (data.constants.toList.map (·.name)) priorRange [] isolated
  let sweepRules := [``Applications.Range.sweep,``Applications.Range.reference,
    ``Library.Reverse.Invariant.step,``Framework.Buffer.implement,``Framework.Buffer.Frame.restore,
    ``Framework.Buffer.Runs.annotate,``Framework.Buffer.Runs.write,``Framework.Buffer.Read.atIndex,
    ``Framework.Buffer.Runs.localInt,``Framework.Buffer.Runs.increase,``Framework.Buffer.Runs.decrease,
    ``Indexed.slice.update,``Indexed.slice.lookup,``Indexed.wp_call2]
  audit "Native range proof" [``Applications.Range.reverseNative]
    (``Applications.Range.implementation :: priorRange)
    (``Framework.definition :: ``Library.Reverse.program :: sweepRules) isolated
  audit "Range schema proof" [``Applications.Range.implementation]
    (``Applications.Range.reverseNative :: priorRange) (``Library.Reverse.Source.func :: sweepRules) isolated
  audit "Replacement with preserved client" [``Applications.Range.verified]
    (bounded ++ [``Library.Reverse.implementation,``Library.Reverse.verified])
    [``Applications.Range.reverseNative,``Library.Reverse.Client.caller] isolated
  audit "Range result" [``Applications.Range.exact_result] [``Library.Reverse.verified]
    [``Applications.Range.verified,``Library.Reverse.witness]
  let arrayClients := [`Theseus.Applications.ReversePublic,`Theseus.Applications.ReverseCaller]
  clientBoundary arrayClients
  importBarrier arrayClients (rangeOld ++ rangeBodies ++
    (rangeClients.erase `Theseus.Library.Reverse.ClientArray) ++
    [`Theseus.Library.Reverse.Instance,`Theseus.Library.Reverse.Syntax,`Theseus.Library.Reverse.Witness,
     `Theseus.Applications.ReverseLink,`Theseus.Applications.ReverseResults,
     `Theseus.Applications.ReverseCallerLink,`Theseus.Applications.ReverseCallerResult])
  importBarrier [`Theseus.Applications.ReverseCallerLink] (rangeOld ++
    [`Theseus.Library.Reverse.Client,`Theseus.Applications.ReverseLink,`Theseus.Library.Reverse.Witness])
  let callerRules := [``Framework.Buffer.Caller.verify,``Framework.Buffer.Caller.Main.array,
    ``Framework.Buffer.Caller.ClientPlan.guard,``Framework.Buffer.Caller.ClientPlan.bind,
    ``Framework.Buffer.Caller.ClientPlan.call,``Framework.Buffer.Caller.ClientPlan.finish,
    ``Framework.Buffer.Caller.cleanup,``Framework.Buffer.Caller.contractOf,
    ``Framework.Buffer.Caller.Observe.cell,``Framework.Buffer.Caller.Observe.localVar,
    ``Indexed.retire_array,``Indexed.fresh_array,``Indexed.slice.split,``Indexed.slice.join,
    ``Applications.Range.fromSpec]
  audit "Automatic range caller" [``Applications.Range.caller]
    (priorRange ++ [``Applications.Range.implementation,``Applications.Range.reverseNative])
    callerRules isolated
  audit "Two replacement proofs" [``Applications.Range.automated]
    (bounded ++ [``Library.Reverse.implementation,``Library.Reverse.Client.caller,
      ``Applications.Range.verified,``Library.Reverse.verified])
    [``Applications.Range.reverseNative,``Applications.Range.caller] isolated
  audit "Independent automatic range result" [``Applications.Range.automatedResult]
    [``Library.Reverse.exact_result,``Applications.Range.exact_result]
    [``Applications.Range.automated,``Library.Reverse.witness,``VerifiedMain.only]
  for mod in header.moduleNames, data in header.moduleData do
    if arrayClients.contains mod then
      audit s!"Range client helpers in {mod}" (data.constants.toList.map (·.name))
        (priorRange ++ [``Applications.Range.implementation,``Applications.Range.reverseNative]) [] isolated
  for n in simulationClaims do
    audit s!"Step-preserving correspondence {n}" [n] (bounded.erase ``Theseus.Steps)
      [``Framework.Lower.Prefix.simulate, ``Framework.Lower.Move.matches,
       ``Framework.Lower.step_image, ``Theseus.Steps, ``Theseus.Ledger.Walk] isolated
  audit "Joint traversal and frame" [``Framework.JointLoop.Model.Laws.rule]
    [`Theseus.Framework.SeparateLoop,`Theseus.Framework.Physical.Checked,``Framework.VC.Plan.run]
    [``Framework.JointLoop.Model.Laws.atTest,``Framework.While.account,
     ``Framework.JointLoop.Model.Laws.continueFrom,``Framework.JointLoop.Model.Laws.advance,
     ``Framework.JointLoop.Model.chargeMove,``Framework.JointLoop.Model.Joint.descent,
     ``Framework.JointLoop.Model.Laws.stop,``Framework.JointLoop.Model.chargeStop,
     ``Framework.JointLoop.Model.Prefix.advance,``Framework.JointLoop.Model.Prefix.update,
     ``Framework.JointLoop.Model.Stop.frame,``Framework.JointLoop.Model.Laws.cleanup,``Indexed.Rule.lift]
  audit "Joint cursor agreement" [``Framework.JointLoop.Model.Laws.splitAt]
    [`Theseus.Framework.SeparateLoop,``Framework.JointLoop.Model.Laws.rule]
    [``Framework.JointLoop.Model.sameTest,``Framework.JointLoop.Model.Charge.agrees,
     ``Framework.JointLoop.Model.Move.unique,``Framework.JointLoop.Model.Laws.stop,
     ``Framework.JointLoop.Model.Laws.advance]
  audit "Mapped method and destructor" [``Framework.Transport.method]
    [`DirectA,`DirectB,`GeneralA,`GeneralB,`Pair.Stable,`TransportSource,`LinkedShift]
    [``Framework.Transport.Realization.invoke,``Framework.Transport.Realization.destroy,
     ``Framework.Transport.Realization.destroyStep,``Framework.Binding.Holds.first,``Framework.Binding.Holds.barrier,
     ``Framework.Transport.rule,``Framework.Transport.segment,``Framework.Transport.Edge.steps,
     ``Framework.Transport.Edge.events,``Framework.Transport.Action.heap_eq,``Framework.Transport.Action.valid,
     ``Framework.Transport.Local.resources,``Framework.Transport.Local.charge,``Indexed.Rule.lift]
  audit "Mapped progress" [``Framework.Transport.Edge.progress]
    [``Framework.Transport.method,``Framework.Transport.segment]
    [``Framework.Transport.Edge.steps,``live_progress]
  audit "Revalidation under final bindings" [``Framework.Revalidate.Plan.Checked.revalidate]
    [``Framework.Revalidate.Plan.Checked.reconstruct,``Framework.Revalidate.Plan.Checked.use]
    [``Framework.Revalidate.Plan.coverage,``Framework.Revalidate.Plan.Matches.reads,
     ``Framework.Revalidate.Plan.Matches.binds,``Framework.Revalidate.Plan.Matches.subst,
     ``Framework.Revalidate.Plan.Matches.sealed,``Framework.Revalidate.Plan.Checked.fresh,
     ``Framework.Revalidate.Plan.Checked.complete,``Framework.Revalidate.Plan.Checked.proof]
  audit "Reconstructed judgment" [``Framework.Revalidate.Plan.Checked.reconstruct]
    [``Framework.Revalidate.File.propose,``Framework.Revalidate.Plan.encode]
    [``Framework.Revalidate.Plan.Checked.revalidate,``Framework.Revalidate.Plan.resolve,
     ``Framework.Revalidate.Plan.capture,``Framework.Revalidate.Policy.choose]
  audit "Receipt application" [``Framework.Revalidate.Plan.Checked.exchange]
    [``Framework.Revalidate.File.parse,``Framework.Revalidate.File.propose,``Framework.Revalidate.Plan.encode]
    [``Framework.Revalidate.Plan.Checked.reopen,``Framework.Revalidate.Plan.Loaded.current,
     ``Framework.Revalidate.Plan.readBack,``Framework.Revalidate.Plan.Checked.use,
     ``Framework.Revalidate.Plan.Checked.revalidate,``Framework.Revalidate.Plan.coverage]
  audit "Trace comparison without fresh search" [``Framework.Revalidate.Plan.Matches]
    [``Framework.Revalidate.Plan.resolve,``Framework.Revalidate.Policy.choose,``Framework.Revalidate.Plan.Checked]
    [``Framework.Revalidate.Plan.capture,``Framework.Revalidate.focus,``Framework.Binding.read,
     ``Framework.Revalidate.World.Settled]
  audit "Ordinal decoding without ranking" [``Framework.Revalidate.Plan.readBack]
    [``Framework.Revalidate.Plan.resolve,``Framework.Revalidate.Policy.choose,``Framework.Revalidate.Plan.encode]
    [``Framework.Revalidate.Policy.rules]
  audit "Read-only scalar entry" [``Framework.Buffer.Scalar.implement]
    [`Theseus.Library,`Theseus.Applications,`Theseus.run,``Framework.Buffer.Runs.write]
    [``Framework.Buffer.Scalar.Body.finish,``Framework.Buffer.Scalar.invoke,
     ``Framework.Buffer.Scalar.enterBound,``Framework.Buffer.Frame.returnTo,
     ``Framework.Buffer.Scalar.bindAll,``Framework.Buffer.Scalar.bindOne,``Framework.Buffer.Frame.leave]
  audit "Read-only argument order" [``Framework.Buffer.Scalar.Contract.order]
    [`Theseus.run,``Framework.Buffer.Scalar.implement]
    [``Framework.Buffer.call_args_order,``gather,``Framework.Buffer.Scalar.Contract]
  audit "Read-only spatial projection" [``Framework.Buffer.Scalar.Contract.call]
    [`Theseus.Library,`Theseus.Applications,`Theseus.run,``Framework.Buffer.Scalar.implement,
     ``Framework.Buffer.Runs.write,``Indexed.slice.update]
    [``Framework.Buffer.wp_call_args,``Framework.Buffer.Frame.restore,
     ``Indexed.slice.lookup,``Framework.Buffer.Scalar.Contract]
  checkDiscovery isolated
  audit "Linked residual rows" [``Framework.Residual.linkedRows]
    [``Framework.Residual.interpret,``Framework.Residual.resumeAt,`Theseus.Applications]
    [``Framework.Residual.complete,``Framework.Residual.linkedStatement,
     ``Framework.Residual.selected,``Framework.Occurrence.At.link,``Header.Linked] isolated
  audit "Open client entry" [``Framework.PublicEntry.begin]
    [``Framework.PublicEntry.project,``Framework.PublicEntry.emit]
    [``Framework.PublicEntry,``Source.Main.begin,``VerifiedMain]
  audit "Entry uniqueness" [``Framework.PublicEntry.unique]
    [``Framework.PublicEntry.project,``Framework.PublicEntry.begin]
    [``Framework.PublicEntry,``initial]
  audit "Linear certificate replay" [``Framework.Pure.Linear.replay]
    [`Theseus.Framework.Pure.Hints,`Theseus.Framework.Pure.Modular,`Theseus.Framework.Dispatch]
    [``Framework.Pure.Linear.check,``Framework.Pure.Linear.cost,``Framework.Pure.Linear.run,
     ``Framework.Pure.Affine.eval_plus,``Framework.Pure.Affine.eval_scale,
     ``Framework.Pure.Valid.cons,``Framework.Pure.Affine.other]
  audit "Universal proofs" universal bounded
    [``CoreLife.mem_outgoing, ``Segment.trans, ``Arguments.call3, ``Eval.postinc, ``Arguments.catchInt] isolated
  audit "All executions" [``To.sound] (bounded ++ executions)
    [``Segment.sound, ``Behavior.MustReach, ``Behavior.exists_run, ``Step] isolated
  for mod in header.moduleNames, data in header.moduleData do
    if shared.contains mod && !data.constants.isEmpty then
      let roots := (data.constants.toList.map (·.name)).filter (!simulationClaims.contains ·)
      let clients := [`Theseus.Trial,`Theseus.Applications,`Theseus.Logic.Counter,`Theseus.Logic.Guard,
         `Theseus.Logic.reference,`Theseus.Logic.restore,`Theseus.Logic.bumpMany,`Theseus.Logic.bumpManyPrefix]
      if concreteClients.contains mod then
        audit s!"Concrete execution {mod}" roots (bounded.erase ``Theseus.run ++ clients)
          [``Theseus.run_sound, ``Reaches]
      else
        audit s!"Generic source infrastructure {mod}" roots (bounded ++ clients) [] isolated
  let restoration := [`Theseus.Applications.RestoreActivated,`Theseus.Applications.RestoreActivatedLink,
    `Theseus.Applications.RestoreContracts,`Theseus.Applications.RestoreCleanup,
    `Theseus.Applications.RestoreLifecycle,`Theseus.Applications.RestoreAttempt,
    `Theseus.Applications.RestoreLink]
  importBarrier restoration
    [`Theseus.Logic.GuardLifecycle,`Theseus.Logic.Guard,`Theseus.Logic.GuardLink,
     `Theseus.Logic.GuardIris,`Theseus.Logic.GuardActions,`Theseus.Logic.RestoreVerified,
     `Theseus.Logic.RestoreClient,`Theseus.Logic.Bump,`Theseus.Logic.Link,`Theseus.Logic.Witnesses]
  importBarrier [`Theseus.Applications.RestoreContracts,`Theseus.Applications.RestoreAttempt]
    [`Theseus.Applications.RestoreCleanup,`Theseus.Applications.RestoreLifecycle,
     `Theseus.Applications.RestoreLink,`Theseus.Applications.Increment]
  let priorRestore := bounded ++ executions ++ [``Guard.constructor_body,``Guard.destructor_body,
    ``Guard.constructor_spec,``Guard.destructor_spec,``Guard.attempt_iris,``Guard.attempt_body,
    ``Guard.attempt_verified,``restore_bump,``restore_client,``restore_verified]
  for mod in header.moduleNames, data in header.moduleData do
    if restoration.contains mod then
      audit s!"Restoration helpers in {mod}" (data.constants.toList.map (·.name)) priorRestore [] isolated
  importBarrier [`Theseus.Applications.RestoreActivated,`Theseus.Applications.RestoreActivatedLink]
    [`Theseus.Applications.RestoreAttempt,`Theseus.Applications.RestoreLink]
  importBarrier [`Theseus.Applications.RestoreActivated]
    [`Theseus.Applications.RestoreCleanup,`Theseus.Applications.RestoreLifecycle,
     `Theseus.Applications.RestoreActivatedLink,`Theseus.Applications.Increment]
  audit "Source-directed activation with three opaque contracts" [``Applications.Restoration.openActivated]
    (priorRestore ++ [`Theseus.Applications.Restoration.openAttempt,`Theseus.Applications.Restoration.attempt_verified,
      ``Applications.Restoration.constructor_body,``Applications.Restoration.guardDispose])
    [``Guard.AttemptSpec,``BumpSpec,``Applications.Restoration.ConstructorSpec,
     ``Applications.Restoration.DestructorSpec,``Applications.Restoration.restoreGuard,
     ``Framework.Activation.enter,``Framework.Activation.Body.statement,``Framework.Activation.Body.call,
     ``Framework.Activation.Body.branch,``Framework.Activation.Body.raise,``Framework.Activation.Body.ret,
     ``Framework.Activation.Cleaning.scalar,``Framework.Activation.Cleaning.explicit,
     ``Framework.Activation.Cleaning.done,``Framework.Activation.Retire.cons,``Framework.Activation.Supply.cons,
     ``Framework.CallLocal.effect,``Framework.Keeps.step,``Action.frame,``end_point,``initialize_point] isolated
  audit "Independent activation link" [``Applications.Restoration.activated]
    (priorRestore ++ [`Theseus.Applications.Restoration.openAttempt,`Theseus.Applications.Restoration.attempt_verified])
    [``Applications.Restoration.openActivated,``Applications.Restoration.constructor_spec,
     ``Applications.Restoration.destructor_spec,``Applications.Restoration.guardDispose,
     ``Framework.Store.assign,``Framework.Write.spec,``Guard.attemptPost,``Guard.event] isolated
  audit "Construction with independent lookup" [``Applications.Restoration.buildGuard] priorRestore
    [``Framework.Construction.execute,``Framework.Construction.field,``Framework.construction,
     ``To.constructOne,``Exec.intField,``To.register] isolated
  audit "Restoration with three opaque contracts" [``Applications.Restoration.openAttempt]
    (priorRestore ++ [``Applications.Restoration.constructor_body,``Applications.Restoration.guardDispose,
      ``Applications.Restoration.increment])
    [``Applications.Restoration.ConstructorSpec,``Applications.Restoration.DestructorSpec,
     ``Guard.AttemptSpec,``BumpSpec,``Framework.Definition.enterBlock,``Framework.CallLocal.effect,
     ``Framework.Drain.untilJump,``Framework.Drain.untilRaise,``Framework.throwBlock,``Framework.branch,
     ``Action.bind,``Action.frame,``end_point,``fresh_point] isolated
  audit "Independent Guard link" [``Applications.Restoration.attempt_verified] priorRestore
    [``Applications.Restoration.openAttempt,``Applications.Restoration.constructor_spec,
     ``Applications.Restoration.destructor_spec,``Applications.Restoration.guardDispose,
     ``Applications.Restoration.increment,``Framework.Keeps.step,``Framework.Store.assign,
     ``Framework.Dispose.explicit,``Framework.Write.spec,``Guard.attemptPost,``Guard.event] isolated
  let writes := [``Framework.Take.rule,``Framework.Take.restore,``Indexed.Rule.frame,
    ``Indexed.Expression.assign,``Indexed.agreement,``Indexed.write,``Indexed.eval_assign]
  for (root,focusLaw) in [
      (``Applications.Spatial.prefixStore,``Indexed.slice.focus),
      (``Applications.Spatial.pointeeStore,``Library.Unique.asset.borrow),
      (``Applications.Spatial.headStore,``Applications.Spatial.payload)] do
    audit s!"Spatial update {root}" [root] (bounded ++ executions)
      (focusLaw :: writes) isolated
  audit "Borrowed ranges" [``Applications.Spatial.lendRange,``Applications.Spatial.restoreRange]
    (bounded ++ executions) [``Indexed.slice.split,``Indexed.slice.join,``Framework.Take.pair] isolated
  audit "Statement write" [``Framework.Statement.framedAssign,``Framework.Designates.subscript]
    (bounded ++ executions)
    [``Framework.Take.rule,``Indexed.agreement,``Indexed.eval_assign,``Indexed.eval_subscript,
     ``Exec.discard,``Indexed.write,``Indexed.Rule.lift] isolated
  audit "Indexed reference output" [``Framework.Output.prove] (bounded ++ executions)
    [``Indexed.Method,``Indexed.Certified.lift,``Library.Method.enter_checked,
     ``Library.Method.leave,``Indexed.agreement,``Indexed.write,``Indexed.Changes.write] isolated
  audit "Ordered cleanup" [``Framework.Scopes.action,``Framework.Dispose.explicit,``Framework.Drain.abort]
    (bounded ++ executions)
    [``Action.lift,``Framework.Drain.scope,``Framework.Drain.members,
     ``Segment.enterDestructor,``Framework.Drain.jump,``Framework.Drain.propagate] isolated
  audit "Restoration on return and propagation" [``Applications.Restoration.finish]
    (bounded ++ executions ++ [``Guard.constructor_body,``Guard.destructor_body,``Guard.discharge,
     ``Guard.attempt_iris,``Guard.attempt_body,``Guard.restore_assignment,``restore_verified])
    [``restore,``Framework.destructor,``Framework.Dispose.explicit,``Framework.Dispose.leaf,
     ``Framework.Drain.scope,``Applications.Restoration.guardDispose,``Guard.event,
     ``Eval.assign,``Eval.member,``Segment.enterDestructor] isolated
  audit "Effectful argument orders" [``Framework.Order.main] (bounded ++ executions)
    [``Framework.Order.wp_owned,``Framework.Order.wp_args,``Framework.Order.wp_call,
     ``wp_call_orders,``agreement,``write_point] isolated
  let noBody := bounded ++ executions ++ [`Theseus.Library.Tutorial.implementation,
    `Theseus.Trial.implementation, `Theseus.Logic.verified, ``VerifiedMain, ``adequacy]
  audit "Nested branch scope exit" [``Framework.Fallthrough.scope,``Framework.Fallthrough.branch]
    noBody [``Arguments.block,``To.leave,``To.choose,``To.step] isolated
  audit "Award body from header" [``Applications.award] noBody
    [``Framework.Definition.refSpec, ``Framework.definition, ``Header.Linked.function,
     ``Library.Tutorial.library, ``Source.Updates.assign, ``Source.Reads.mul, ``RefSpec.prove] isolated
  audit "Penalty body with two paths" [``Applications.penalty] noBody
    [``Framework.Definition.refSpec, ``Framework.definition, ``Trial.program,
     ``Source.Body.branch, ``Source.Reads.sub, ``RefSpec.prove] isolated
  let oldIncrement := [``reference_bump, ``prefix_bump, ``bump_body, ``prefix_body,
    ``bump_spec, ``ref_spec, ``reference_verified]
  let ban := noBody ++ oldIncrement ++ [``reference_client]
  for mod in header.moduleNames, data in header.moduleData do
    if increments.contains mod then
      audit s!"Independent helpers in {mod}" (data.constants.toList.map (·.name)) ban [] isolated
  audit "Increment with arbitrary initial store" [``Applications.reference_bump] ban
    [``Bump, ``reference, ``Applications.increment, ``Framework.Definition.write,
     ``Framework.Store.assign, ``Framework.WriteReturn.ret, ``Eval.assign, ``ref_entry] isolated
  audit "Prefix increment with arbitrary initial store" [``Applications.prefixIncrement] ban
    [``bumpManyPrefix, ``Framework.Definition.write, ``Framework.WriteBody.preinc, ``Eval.preinc] isolated
  audit "Reference permission with arbitrary initial store" [``Applications.reference_spec] ban
    [``BumpSpec, ``Applications.reference_bump, ``Applications.bump_spec, ``Framework.Write.spec,
     ``Triple.inspect, ``Triple.lift, ``write_point] isolated
  audit "Increment with the original caller" [``Applications.implementationVerified]
    (oldIncrement ++ bounded ++ executions ++ [``adequacy])
    [``Applications.reference_bump, ``Applications.bump_spec, ``reference_client, ``Linked.link] isolated
  let noTrial := [``Trial.implementation, ``Trial.caller, ``Trial.Dial.implementation,
    ``Trial.Dial.caller, ``Library.Tutorial.implementation, ``Library.Tutorial.caller,
    ``reference_client] ++ oldIncrement
  let implementations := [``Applications.increment, ``Applications.reference_bump,
    ``Applications.bump_spec, ``Applications.award, ``Applications.penalty,
    ``Applications.rotate, ``Applications.signedUpdate, ``Applications.dialWrite, ``Applications.signedWrite]
  for mod in header.moduleNames, data in header.moduleData do
    if scalarClients.contains mod then
      audit s!"Open scalar helpers in {mod}" (data.constants.toList.map (·.name))
        (noTrial ++ implementations ++ bounded ++ executions ++ [``adequacy]) [] isolated
  audit "New scalar implementations" [``Applications.rotate, ``Applications.signedUpdate]
    (noTrial ++ noBody) [``Framework.Definition.refSpec, ``Source.Body.branch, ``Source.Updates.dec,
     ``Trial.Dial.program, ``Applications.signedProgram] isolated
  let priorClients := [``Applications.referenceClient, ``Applications.referenceCaller,
    ``Applications.dialCaller, ``Applications.signedCaller, ``Applications.signedUpdate, ``Applications.rotate]
  audit "Exact integer effects" [``Applications.dialWrite,``Applications.signedWrite]
    (priorClients ++ noTrial ++ noBody) [``Framework.Definition.write, ``Framework.WriteBody.branch,
      ``Trial.Dial.program, ``Applications.signedProgram] isolated
  for (caller,impl,link,safe,exactResult,witness,rule) in [
      (``Applications.referenceDirect,``Applications.bump_spec,``Applications.referenceDirectVerified,
       ``Applications.referenceDirectSafe,``Applications.referenceDirectExact,``reference_witness,
       ``Framework.Client.useEffect),
      (``Applications.dialDirect,``Applications.dialWrite,``Applications.dialDirectVerified,
       ``Applications.dialDirectSafe,``Applications.dialDirectExact,``Trial.Dial.witness,
       ``Framework.Client.resumeEffect),
      (``Applications.signedDirect,``Applications.signedWrite,``Applications.signedDirectVerified,
       ``Applications.signedDirectSafe,``Applications.signedDirectExact,``Applications.signedWitness,
       ``Framework.Client.frameEffect)] do
    let ban := priorClients ++ noTrial ++ bounded ++ executions
    audit s!"Key-based client {caller}" [caller] (implementations ++ ban)
      [rule,``Framework.Client.direct,``VerifiedMain,``RefEffect,``Source.Main.begin,``Source.Finish.ret,
       ``Triple.use] isolated
    audit s!"Key-based link {link}" [link] (``adequacy :: ban) [caller,impl,``VerifiedMain] isolated
    audit s!"Key-based safety {safe}" [safe] (priorClients ++ noTrial ++ bounded)
      [link,``VerifiedMain.normal,``adequacy] isolated
    audit s!"Key-based outcomes {exactResult}" [exactResult] (priorClients ++ noTrial)
      [link,witness,``VerifiedMain.only]
  audit "Reference contract adapter" [``Applications.referenceClient]
    (noTrial ++ implementations ++ bounded) [``Applications.referenceCaller, ``BumpSpec] isolated
  audit "Call with a negative local and a frame" [``Applications.signedCaller]
    (noTrial ++ implementations ++ bounded)
    [``Framework.Client.negative, ``Source.Main.callFrame, ``Source.Reads.kept] isolated
  audit "Two consecutive direct calls" [``Applications.dialCaller]
    (noTrial ++ implementations ++ bounded) [``Source.Resume.call] isolated
  for (caller,impl,link,safe,exactResult,witness) in [
      (``Applications.referenceClient,``Applications.bump_spec,``Applications.referenceVerified,
       ``Applications.referenceSafe,``Applications.referenceExact,``reference_witness),
      (``Applications.penaltyCaller,``Applications.penalty,``Applications.penaltyVerified,
       ``Applications.penaltySafe,``Applications.penaltyExact,``Trial.witness),
      (``Applications.awardCaller,``Applications.award,``Applications.awardVerified,
       ``Applications.awardSafe,``Applications.awardExact,``Library.Tutorial.witness),
      (``Applications.dialCaller,``Applications.rotate,``Applications.dialVerified,
       ``Applications.dialSafe,``Applications.dialExact,``Trial.Dial.witness),
      (``Applications.signedCaller,``Applications.signedUpdate,``Applications.signedVerified,
       ``Applications.signedSafe,``Applications.signedExact,``Applications.signedWitness)] do
    audit s!"Client {caller}" [caller] (noTrial ++ implementations ++ bounded ++ executions)
      [``VerifiedMain, ``RefSpec, ``Source.Main.begin, ``Source.Finish.ret, ``Triple.use] isolated
    audit s!"Client link {link}" [link] (noTrial ++ bounded ++ executions ++ [``adequacy])
      [caller,impl,``VerifiedMain] isolated
    audit s!"Client prefixes {safe}" [safe] (noTrial ++ bounded)
      [link,``VerifiedMain.normal,``adequacy] isolated
    audit s!"Client outcomes {exactResult}" [exactResult] noTrial [link,witness,``VerifiedMain.only]
  audit "Reference replacement link" [``Applications.referenceVerified] (noTrial ++ bounded)
    [``Applications.reference_bump, ``Applications.bump_spec, ``Applications.referenceClient, ``Linked.link] isolated
  audit "Negative initializer witness" [``Applications.signedWitness]
    [``VerifiedMain,``adequacy,``wp] [``Applications.signedProgram,``initial_sound,``Theseus.run]
  audit "Wrong signed claim" [``Applications.signedWrong] [``Applications.signedVerified]
    [``Applications.signedWitness,``VerifiedMain.only]
  audit "Fresh header caller" [
     ``Library.Tutorial.caller]
    (bounded ++ executions ++ [
     ``Library.Tutorial.implementation,``Library.Tutorial.program,
     ``Library.Tutorial.more,``Library.Tutorial.library])
    [
     ``Library.Tutorial.Spec,``Source.Main.begin,
     ``VerifiedMain,``Step] isolated
  audit "Both header links" [
     ``Library.Tutorial.verified,``Library.Tutorial.more_verified]
    (bounded ++ executions ++ [
     ``adequacy])
    [
     ``Library.Tutorial.caller,``Library.Tutorial.entry,
     ``Library.Tutorial.more_entry,``Library.Tutorial.implementation,
     ``Library.Tutorial.linked,``Library.Tutorial.more_linked,
     ``Header.Linked,``RefSpec.prove] isolated
  audit "Both header outcomes" [
     ``Library.Tutorial.exact_result,``Library.Tutorial.more_exact_result,
     ``Library.Tutorial.reject_old_score]
    ([``explore])
    [
     ``Library.Tutorial.verified,``Library.Tutorial.more_verified,
     ``Library.Tutorial.witness,``Library.Tutorial.more_witness,
     ``adequacy,``initial_sound]
  audit "Open vector clients" [
     ``Library.Mini.Caller.verify,``Library.Mini.History.verify]
    (bounded ++ executions ++ [
     ``Library.Mini.implementation,``Library.Mini.History.implementation,
     ``Library.Mini.concrete,``Library.Mini.library,
     ``Library.Mini.historyProgram,``Library.Mini.program])
    [
     ``Library.Mini.Caller.enterScript,``Library.Mini.Caller.start,
     ``Library.Mini.Caller.fill,``Library.Mini.Caller.close,
     ``Library.Mini.Caller.rollbackRule,``Library.Mini.Caller.reuseRule,
     ``Library.Mini.Caller.reserves,``Library.Mini.History.enter,
     ``Library.Mini.History.history,``Library.Mini.History.sequence,
     ``Library.Mini.History.Trace.capacity,``VerifiedMain,
     ``Step] isolated
  audit "Vector rollback and transfer" [
     ``Library.Mini.History.observe_failure,``Library.Mini.History.exchange,
     ``Library.Mini.History.Trace.conservation,``Library.Mini.History.Trace.no_leak,
     ``Library.Mini.History.Trace.rollback]
    (bounded ++ executions ++ [
     ``Library.Mini.implementation,``Library.Mini.History.implementation,
     ``Library.Mini.concrete,``Library.Mini.library,
     ``Library.Mini.historyProgram,``Library.Mini.program])
    [
     ``Library.Mini.History.Step.index,``Library.Mini.History.command_rule,
     ``Library.Mini.History.switch,``Library.Mini.History.beside,
     ``Library.Mini.History.Trace.cost,``Step] isolated
  audit "Both vector links" [
     ``Library.Mini.clientVerified,``Library.Mini.History.clientVerified]
    (bounded ++ executions ++ [
     ``adequacy])
    [
     ``Library.Mini.Caller.verify,``Library.Mini.History.verify,
     ``Library.Mini.implementation,``Library.Mini.History.implementation,
     ``Library.Mini.Push.implementation,``Library.Mini.Relocate.implementation,
     ``Library.Mini.Reserve.implementation,``Library.Mini.History.linked,
     ``Header.Linked] isolated
  audit "Both vector outcomes" [
     ``Library.Mini.exactResult,``Library.Mini.History.exactResult,
     ``Library.Mini.reject_early,``Library.Mini.History.reject_previous]
    ([``explore])
    [
     ``Library.Mini.clientVerified,``Library.Mini.History.clientVerified,
     ``Library.Mini.witness,``Library.Mini.History.witness,
     ``adequacy,``initial_sound]
  audit "Concurrent WP and adequacy" [
     ``Library.Concurrent.Verified.adequacy,``Library.Concurrent.Verified.wp,
     ``Library.Concurrent.Invariant.exclusive]
    (bounded ++ executions ++ [
     ``Library.Concurrent.program,``Library.Concurrent.Cell.program,
     ``Library.Queue.concrete])
    [
     ``Library.Concurrent.Verified.setup,``Library.Concurrent.Invariant.allocate,
     ``Library.Concurrent.Invariant.run,``Library.Concurrent.Invariant.progress,
     ``Library.Concurrent.Invariant.join,``Library.Concurrent.Invariant.step,
     ``Library.Concurrent.acquire,``Library.Concurrent.access,
     ``Library.Concurrent.release,``Library.Concurrent.Mutex.exclusive,
     ``Library.Concurrent.cwp_sound,``Library.Concurrent.Path.raceFree,
     ``Library.Concurrent.Race.Trace.raceFree,``Library.Concurrent.Race.Trace.ordered,
     ``Step,``Logic.allocate] isolated
  audit "Protected cell client" [
     ``Library.Concurrent.Cell.verify]
    (bounded ++ executions ++ [
     ``Library.Concurrent.Cell.implementation,``Library.Concurrent.Cell.program])
    [
     ``Library.Concurrent.Cell.init,``Library.Concurrent.Cell.method,
     ``Library.Concurrent.Cell.returnRule,``Library.Concurrent.Cell.call,
     ``Library.Concurrent.Cell.cleanup,``Step] isolated
  audit "Protected cell safety" [
     ``Library.Concurrent.Cell.only,``Library.Concurrent.Cell.progress,
     ``Library.Concurrent.Cell.afterJoins]
    (bounded ++ executions)
    [
     ``Library.Concurrent.Cell.verified,``Library.Concurrent.Cell.verify,
     ``Library.Concurrent.Cell.implementation,``Library.Concurrent.Cell.entry,
     ``Library.Concurrent.Cell.commits,``Library.Concurrent.Verified.adequacy,
     ``Library.Concurrent.Verified.prefix,``Header.Linked] isolated
  audit "Open concurrent FIFO" [
     ``Library.Concurrent.FIFO.verify]
    (bounded ++ executions ++ [
     ``Library.Concurrent.program,``Library.Queue.concrete,
     ``Library.Queue.library,``Library.Queue.certified])
    [
     ``Library.Concurrent.FIFO.init,``Library.Concurrent.FIFO.method,
     ``Library.Concurrent.FIFO.push_observe,``Library.Concurrent.FIFO.pop_observe,
     ``Library.Concurrent.FIFO.returnRule,``Library.Concurrent.Setup.pre,
     ``Library.Concurrent.Setup.cleanup,``Library.Queue.CertifiedSpec,
     ``Indexed.Method.segment,``Indexed.agreement,
     ``Step] isolated
  audit "FIFO linkage and histories" [
     ``Library.Concurrent.FIFO.linearizable,``Library.Concurrent.FIFO.safety,
     ``Library.Concurrent.FIFO.finished,``Library.Concurrent.FIFO.only]
    (bounded ++ executions)
    [
     ``Library.Concurrent.FIFO.verified,``Library.Concurrent.FIFO.verify,
     ``Library.Concurrent.FIFO.entry,``Library.Concurrent.FIFO.link,
     ``Library.Concurrent.FIFO.Entry.afterJoins,``Library.Concurrent.FIFO.Entry.extracts,
     ``Library.Concurrent.FIFO.recover,``Library.Concurrent.FIFO.refinement,
     ``Library.Concurrent.FIFO.linearizes,``Library.Concurrent.FIFO.conservation,
     ``Library.Concurrent.FIFO.completed,``Library.Concurrent.FIFO.joined,
     ``Library.Concurrent.FIFO.scripts,``Library.Concurrent.History.Schedule.linearizes,
     ``Library.Concurrent.History.Schedule.conservation,``Library.Concurrent.History.Placed.explains,
     ``Library.Concurrent.Verified.adequacy,``Library.Queue.certified,
     ``Header.Linked,``Step] isolated
  audit "FIFO release and live teardown" [
     ``Library.Concurrent.FIFO.clean]
    (bounded)
    [
     ``Library.Concurrent.FIFO.teardown,``Library.Concurrent.FIFO.release,
     ``Library.Concurrent.Verified.recover,``Library.Concurrent.Snapshot.step,
     ``Library.Concurrent.Returned.onward,``Library.Concurrent.Setup.cleanup,
     ``Segment.factor,``Step] isolated
  audit "Machine schedules and exact concurrent outcomes" [
     ``Library.Concurrent.Cell.exactResult,``Library.Concurrent.FIFO.exactResult,
     ``Library.Concurrent.FIFO.reject_deterministic,``Library.Concurrent.FIFO.Witness.reject_changed]
    ([``explore])
    [
     ``Library.Concurrent.Cell.only,``Library.Concurrent.Cell.Witness.reaches,
     ``Library.Concurrent.FIFO.only,``Library.Concurrent.FIFO.Witness.one,
     ``Library.Concurrent.FIFO.Witness.zero,``Library.Concurrent.Scheduler.run,
     ``Library.Concurrent.Scheduler.play,``Step]
  audit "Per-operation ring overloads" [
     ``Library.Ring.Client.Mixed.sequence]
    (bounded ++ executions ++ [
     ``Library.Ring.implementation,``Library.Ring.weighted,
     ``Library.Ring.window])
    [
     ``Library.Ring.Client.Mixed.invoke,``Library.Ring.Client.Mixed.Command.Allowed.scopes,
     ``Step] isolated
  -- A witness reconstructed without the known search functions must not
  -- be used to prove verification either. Check each close separately.
  for proof in [``reference_verified,``bumpMany_verified,``bumpManyPrefix_verified,
                ``counter_verified,``restore_verified,``Tutorial.verified,
                ``Trial.verified,``Trial.Tariff.verified,``Trial.Dial.verified] do
    audit s!"Closed proof {proof}" [proof] (bounded ++ executions ++ [``adequacy])
      [``VerifiedMain,``wp,``world,``Triple.use] isolated
  audit "Local contracts" [``Bump,``Many,``Guard.Attempt,``Guard.Constructor,``Guard.Destructor,``Eval,``Exec]
    (bounded ++ executions ++ [``initial, ``VerifiedMain, ``adequacy])
    [``Segment,``Step,``RollbackTrace.observe,``HasInt,``Guard.Obligation] isolated
  audit "Iris contracts" [``ExprWP,``StmtWP,``Call,``Action]
    (bounded ++ executions ++ [``initial,``VerifiedMain,``adequacy])
    [``Triple,``cont,``wp,``world,``Step] isolated
  audit "Public function specifications" [``BumpSpec,``ManySpec,``Guard.AttemptSpec,
     ``Guard.ConstructorSpec,``Guard.DestructorSpec,``RefSpec,
     ``Counter.AdvanceSpec,``Counter.IncSpec,``Counter.ReadSpec,``Counter.CtorSpec]
    (bounded ++ executions ++ [``initial,``VerifiedMain,``adequacy,``Bump,``Many,``Guard.Attempt])
    [``Call,``point,``intPost,``Guard.attemptPost,``Guard.event] isolated
  audit "Permission operations"
    [``exclusive,``agreement,``fresh_point,``write_point,``end_point,``stale,
     ``point_access,``wrong_generation,``write_frame]
    (bounded ++ executions ++ [``initial,``wp])
    [``point,``world,``Models,``inventory,``ticket,``inventory.lookup,``inventory.issue,
     ``inventory.update,``inventory.retire,``Iris.ghost_map_elem_ne,``Iris.ghost_map_lookup,
     ``Iris.ghost_map_update,``Iris.ghost_map_delete,``Iris.ghost_map_insert] isolated
  importBarrier [`Theseus.Logic] [`Theseus.Library.Queue.Links,`Theseus.Library.Queue.Library,
    `Theseus.Library.Queue.A,`Theseus.Library.Queue.B,`Theseus.Library.Reverse.Program]
  importBarrier [`Theseus.Library.QueueAPI] [`Theseus.Library.QueueModel,`Theseus.Library.Queue.Library]
  for (link, client, other) in [(``Library.Queue.linkA,``Library.Queue.clientA,``Library.Queue.clientB),
      (``Library.Queue.linkB,``Library.Queue.clientB,``Library.Queue.clientA)] do
    audit s!"Queue inclusion {link}" [link] (bounded ++ executions ++ [other])
      [``Header.Linked,``Library.Queue.library,client] isolated
  audit "Indexed expression rules" [``Indexed.Expression.read,``Indexed.Expression.assign,
     ``Indexed.Rule.frame,``Indexed.replace,``Indexed.write_frame]
    (bounded ++ executions ++ [``initial,``VerifiedMain,``adequacy])
    [``wp,``Step,``Indexed.heap,``Indexed.agreement,``Indexed.Slot.frame,``Indexed.write,
     ``inventory.update,``Indexed.wrong_generation,``Memory.changeScalar,``Memory.initScalar] isolated
  importBarrier [`Theseus.Library.Reverse.Contract] [`Theseus.Library.Reverse.Program,
    `Theseus.Library.Reverse.Steps,`Theseus.Library.Reverse.Memory,`Theseus.Library.Reverse.Instance]
  audit "Slice transfer" [``Indexed.fresh_array,``Indexed.retire_array,``Indexed.slice.update,
      ``Indexed.slice.disjoint,``Indexed.Range.one_past]
    (bounded ++ executions ++ [``initial,``VerifiedMain,``adequacy])
    [``Indexed.owner,``Indexed.slice,``inventory.issue,``inventory.retire,``Indexed.slice.focus,
     ``Indexed.write,``Indexed.exclusive,``Memory.offset] isolated
  audit "Live scalar regions" [``Indexed.fresh_region,``Indexed.retire_region,
      ``Indexed.borrow_cannot_free,``Indexed.slice.focus,``Indexed.slice.join,``Indexed.slice.split]
    (bounded ++ executions ++ [``initial,``VerifiedMain,``adequacy])
    [``Indexed.region,``Indexed.region.focus,``Indexed.region.split,``Indexed.region.join,
     ``Indexed.stale_owner,``Iris.pure_soundness,``inventory.issue,``inventory.retire] isolated
  audit "Allocation and release" [``Library.Dynamic.new_scalar,``Library.Dynamic.new_scalar_uninit,
      ``Library.Dynamic.new_uninit,``Library.Dynamic.new_array,``Library.Dynamic.delete,
      ``Library.Dynamic.delete_null,``Library.Dynamic.rollback,``Library.Dynamic.invalid_throws,
      ``Library.Dynamic.cutoff] (bounded ++ executions ++ [``initial,``VerifiedMain,``adequacy])
    [``Step,``Segment,``Memory.leave_dynamic_array,``Library.Dynamic.Clauses.items,
     ``Library.Dynamic.free,``short_array_throws,``Library.Dynamic.Plain.expire] isolated
  importBarrier [`Theseus.Library.Dynamic.Rules]
    [`Theseus.Library.Dynamic.Program,`Theseus.Library.Dynamic.Source,
     `Theseus.Library.Dynamic.Witness,`Theseus.Library.Reverse.Body]
  audit "Dynamic ownership rules" [``Library.Dynamic.new_scalar_rule,
      ``Library.Dynamic.new_scalar_uninit_rule,``Library.Dynamic.new_uninit_rule,
      ``Library.Dynamic.new_array_rule,``Library.Dynamic.delete_rule,
      ``Library.Dynamic.delete_null_rule,``Library.Dynamic.invalid_rule,
      ``Library.Dynamic.Allocated.borrow_cannot_delete]
    (bounded ++ executions ++ [``initial,``VerifiedMain,``adequacy,``Library.Dynamic.program])
    [``Step,``Indexed.Rule.lift,``Indexed.Rule.inspect,``Indexed.fresh_region,
     ``Indexed.retire_region,``Indexed.borrow_cannot_free,``Indexed.owner_agreement,
     ``Library.Dynamic.Clauses.prefix_items,``Library.Dynamic.invalid_throws,
     ``Library.Dynamic.delete,``Library.Dynamic.delete_null] isolated
  audit "Dynamic execution witness" [``Library.Dynamic.witness] [``VerifiedMain,``adequacy]
    [``Library.Execution.witness,``Library.Dynamic.program,``initial_sound]
  importBarrier [`Theseus.Library.Dynamic.Client,`Theseus.Library.Dynamic.Handler]
    [`Theseus.Library.Dynamic.Program,`Theseus.Library.Dynamic.Library,
     `Theseus.Library.Dynamic.Source,`Theseus.Library.Dynamic.Link,
     `Theseus.Library.Dynamic.EventWitness,`Theseus.Library.Dynamic.RollbackProgram,
     `Theseus.Library.Dynamic.RollbackLink,`Theseus.Library.Execution,
     `Theseus.Library.Reverse.Body,`Theseus.Library.Reverse.Instance]
  audit "Borrowed dynamic reversal" [``Library.Dynamic.Client.verify]
    (bounded ++ executions ++ [``adequacy,``Library.Dynamic.program,
      ``Library.Reverse.implementation,``Library.Dynamic.reverse_spec])
    [``Library.Reverse.Spec,``Library.Dynamic.new_array,``Library.Dynamic.Allocated.issue,
     ``Library.Reverse.Client.invoke_expr,``Library.Dynamic.delete_rule,
     ``Library.Reverse.Client.cleanup_regions,``Indexed.retire_region,``VerifiedMain] isolated
  audit "Dynamic reverse link" [``Library.Dynamic.verified] (bounded ++ executions ++ [``adequacy])
    [``Library.Dynamic.Client.verify,``Library.Dynamic.reverse_spec,``Library.Dynamic.linked,
     ``Library.Dynamic.entry,``Library.Reverse.implementation,``VerifiedMain,``wp] isolated
  audit "Dynamic reverse safety" [``Library.Dynamic.safe] bounded
    [``adequacy,``Library.Dynamic.verified] isolated
  audit "Interrupted initializer" [``Library.Dynamic.Rollback.rule]
    (bounded ++ executions ++ [``initial,``VerifiedMain,``Library.Dynamic.rollbackProgram])
    [``Library.Dynamic.begin_array,``Library.Dynamic.Clauses.prefix_items,``Arguments.propagate,
     ``Library.Dynamic.Rollback.cleanup,``Indexed.heap.transport,``Indexed.Rule.lift,
     ``Library.Dynamic.Rollback.exception_live,``Step] isolated
  audit "Caught initializer exception" [``Library.Dynamic.Rollback.verified]
    (bounded ++ executions ++ [``adequacy])
    [``Library.Dynamic.Rollback.entry,``Library.Dynamic.Rollback.verify,
     ``Library.Dynamic.Rollback.rule,``Library.Dynamic.Rollback.conditional,
     ``Arguments.catchInt,``Arguments.endCaught,``VerifiedMain,``wp] isolated
  audit "Caught exception safety" [``Library.Dynamic.Rollback.safe] bounded
    [``adequacy,``Library.Dynamic.Rollback.verified] isolated
  for proof in [``Library.Dynamic.event_witness,``Library.Dynamic.Rollback.event_witness] do
    audit s!"Storage witness {proof}" [proof] [``VerifiedMain,``adequacy,``explore]
      [``Library.Execution.completed,``AllocationTrace.record_sound,``run,``step_sound]
  for (exactResult,only,witness) in [(``Library.Dynamic.exact_result,``Library.Dynamic.only,``Library.Dynamic.witness),
      (``Library.Dynamic.Rollback.exact_result,``Library.Dynamic.Rollback.only,``Library.Dynamic.Rollback.witness)] do
    audit s!"Dynamic exact result {exactResult}" [exactResult] [``explore] [only,witness,``adequacy]
  audit "Whole block transfers" [``Library.Unique.handle.transfer,``Library.Unique.handle.move,
      ``Library.Unique.handle.ready,``Library.Unique.asset.exclusive,``Library.Unique.asset.dispose]
    (bounded ++ executions ++ [``initial,``VerifiedMain,``adequacy])
    [``Indexed.heap.exchange,``Batch.exchange,``inventory.issue,``inventory.retire,
     ``Indexed.Valid.record,``Indexed.Valid.single,``Library.Dynamic.delete_rule,
     ``Indexed.agreement,``Indexed.owner_exclusive] isolated
  audit "UniqueInt receiver" [``Library.Unique.get]
    (bounded ++ executions ++ [``initial,``VerifiedMain,``adequacy])
    [``Library.Method.enter_checked,``Library.Unique.Source.get_def,``Library.Unique.Inside.read,
     ``Header.Linked,``Library.Unique.finish,``Step] isolated
  audit "List execution witnesses" [``Library.IntList.history,``Library.IntList.witness]
    [``VerifiedMain,``adequacy,``explore]
    [``Library.Execution.completed,``Library.IntList.program,``AllocationTrace.record_sound,``initial_sound]
  audit "List linkage" [``Library.IntList.linked] (bounded ++ executions)
    [``Header.Linked,``Library.IntList.program,``Library.IntList.library] isolated
  for (link, client, other) in [(``Library.Ring.linkWindow,``Library.Ring.window,``Library.Ring.weighted),
      (``Library.Ring.linkWeighted,``Library.Ring.weighted,``Library.Ring.window)] do
    audit s!"Upstream inclusion {link}" [link] (bounded ++ executions ++ [other])
      [``Header.Linked,``Library.Ring.library,client] isolated
  importBarrier [`Theseus.Library.Unique.Client,`Theseus.Library.Unique.Leave,`Theseus.Library.Unique.Apply,`Theseus.Library.Unique.Move]
    [`Theseus.Library.Unique.Methods,`Theseus.Library.Unique.MoveMethods,`Theseus.Library.Unique.Library,
     `Theseus.Library.Unique.Layout,`Theseus.Library.Unique.ProgramA,`Theseus.Library.Unique.ProgramB,
     `Theseus.Library.Unique.Witness,`Theseus.Library.Unique.EventWitness]
  let localRules := bounded ++ executions ++ [``initial,``VerifiedMain,``adequacy]
  audit "Counted callback" [``Framework.Counted.prove,``Framework.Counted.advance]
    (localRules ++ [`Theseus.Logic.many_spec,`Theseus.Logic.many_body,`Theseus.Logic.Bump])
    [``Framework.Counted.Annotated,``CanonicalRefEffect,``CountEffect,``counted_loop_canonical,
     ``ManyProof.Caller.InvOwn,``wp_loop_head,``point,``Step] isolated
  audit "Counted client" [``Framework.Counted.call,``Framework.Counted.pending]
    (bounded ++ executions ++ [``adequacy,``counted_loop_canonical,`Theseus.Logic.many_client_at])
    [``CountEffect,``counted_main,``Triple.use,``VerifiedMain,``wp,``world] isolated
  checkMixed bounded executions isolated
  checkSlots localRules isolated
  checkSeries bounded executions isolated
  checkFailedConstruction bounded executions isolated
  checkIntegral bounded executions isolated
  checkBoundary bounded executions isolated
  checkReusing bounded executions isolated
  audit "Source-selected placement" [``Framework.Renewal.renew] localRules
    [``Framework.Renewal.evaluate,``Framework.Renewal.published,``Indexed.transition,``Indexed.init_slot,
     ``Indexed.Rule.lift,``Memory.changeScalar_gap] isolated
  audit "Replacement invalidates the old ticket" [``Framework.Renewal.Published.stale] localRules
    [``Indexed.wrong_generation,``Memory.intSlot_iff] isolated
  audit "While with a memory-changing guard" [``Framework.VC.Plan.run] localRules
    [``Framework.VC.LoopSite,``Framework.VC.Plan.Advanced,``Framework.VC.Traversal,
     ``Framework.CheckedExec,``Framework.While.account,``Step] isolated
  audit "Checked ranked annotation" [``Framework.VC.loop,``Framework.VC.advance] localRules
    [``Framework.Position,``Framework.VC.Preserves,``Framework.Buffer.Runs.annotate,
     ``Framework.Buffer.Runs.loop,``Framework.Buffer.Holds,``Step] isolated
  audit "Relational effect" [``Framework.VC.Effects.finish,``Framework.VC.Effects.store] localRules
    [``Framework.VC.Effects.post,``Framework.VC.Effects.outcome,``Framework.settle,``Indexed.Rule,
     ``Indexed.write,``Step] isolated
  let priorSearch := [`Theseus.Library.Search.Operators,`Theseus.Library.Search.Traversal,`Theseus.Library.Search.Expressions,
    `Theseus.Library.Search.Compare,`Theseus.Library.Search.Call,`Theseus.Library.Search.Engine,
    `Theseus.Library.Search.RawFrame,`Theseus.Library.Search.ObjectFrame,`Theseus.Library.Search.Raw,
    `Theseus.Library.Search.Objects,`Theseus.Library.Search.Implementation,`Theseus.Library.Search.Translation,
    `Theseus.Library.Search.Client,`Theseus.Library.Search.ClientStart,`Theseus.Library.Search.ClientCleanup,
    `Theseus.Library.Search.ClientRules,`Theseus.Library.Search.Link,`Theseus.Library.Search.Results,
    `Theseus.Library.Search.Witness]
  let seekModules := header.moduleNames.toList.filter ((`Theseus.Applications.Seek).isPrefixOf ·)
  importBarrier seekModules (priorSearch ++ [`Theseus.Library.Search.ClientSyntax,
    `Theseus.Library.Search.Cursor,`Theseus.Library.Search.Pointer,`Theseus.Library.Search.Links])
  importBarrier [`Theseus.Applications.Seek.Body] [`Theseus.Library.Search.Library,
    `Theseus.Applications.Seek.Selected,`Theseus.Applications.Seek.SelectedAt]
  importBarrier [`Theseus.Applications.Seek.ImplementationAt]
    [`Theseus.Applications.Seek.Implementation,`Theseus.Applications.Seek.Selected]
  let mut seekRoots := []
  let mut seekDefs : Std.HashMap Name ConstantInfo := {}
  for mod in header.moduleNames, data in header.moduleData do
    if seekModules.contains mod then
      for c in data.constants do
        seekRoots := c.name :: seekRoots
        seekDefs := seekDefs.insert c.name c
  -- The same reduction lemmas are generated in each isolated proof.
  -- Require an identical declaration in the new, independently imported modules.
  let generatedSeek := [
    `Theseus.Library.LocalAggregate.Site.named.eq_1,`Theseus.Library.LocalAggregate.Site.scheduled.eq_1,
    `Theseus.Library.Search.Frame.ptrValue.eq_1,`Theseus.Library.Search.Frame.site.eq_1,
    `Theseus.Library.Search.Frame.stage.eq_1,`Theseus.Library.Search.Frame.started.eq_1,
    `Theseus.Library.Search.Mode.extra.eq_1,`Theseus.Library.Search.Mode.extra.eq_2,
    `Theseus.Library.Search.Mode.extra.match_1.congr_eq_1,`Theseus.Library.Search.Mode.extra.match_1.congr_eq_2,
    `Theseus.Library.Search.Mode.room.eq_1,`Theseus.Library.Search.Mode.width.eq_1,
    `Theseus.Library.Search.Mode.width.eq_2,`Theseus.Library.Search.Mode.width.match_1.congr_eq_1,
    `Theseus.Library.Search.Mode.width.match_1.congr_eq_2,`Theseus.Library.Search.Source.algorithm.eq_1,
    `Theseus.Library.Search.Source.info.eq_1,`Theseus.Library.Search.Template.ptr.eq_1,
    `Theseus.Library.Search.Window.pos.eq_1]
  let mut excludeSeek := isolated
  for mod in header.moduleNames, data in header.moduleData do
    if priorSearch.contains mod then
      for c in data.constants do
        if generatedSeek.contains c.name then
          if let some fresh := seekDefs[c.name]? then
            if c.type == fresh.type && c.value? (allowOpaque := true) == fresh.value? (allowOpaque := true) then
              continue
        excludeSeek := excludeSeek.insert c.name
  audit "First match including private helpers" seekRoots localRules [] excludeSeek
  audit "Open first match" [``Applications.Seek.generic]
    (``Library.Search.library :: localRules)
    [``Library.Search.Matches,``Library.Search.Layout,``Library.Search.Spec,``Indexed.Invocation.observed,
     ``Applications.Seek.Raw.dictionary,``Applications.Seek.Objects.dictionary,
     ``Applications.Seek.Operations.traverse,``Framework.While.account,
     ``Framework.Guard.andSkip,``Framework.Guard.andThen,``Framework.Guard.unequal,``Framework.Guard.inBlock,
     ``Applications.Seek.Operators.dereference,``Applications.Seek.Operators.increment,
     ``Applications.Seek.Operators.equal,``Applications.Seek.Operators.unequal,
     ``Applications.Seek.genericAt,``Applications.Seek.originalAt,``Applications.Seek.MatchesAt,
     ``Framework.Sites.function,``Step] excludeSeek
  audit "Selected first match" [``Applications.Seek.implementation] localRules
    [``Header.Linked,``Library.Search.library,``Applications.Seek.generic,``Applications.Seek.symbols,
     ``Applications.Seek.selectedAt,``Applications.Seek.instantiated,``Applications.Seek.locations,
     ``Framework.definition,``Framework.Part.formal,``Framework.Part.binding] excludeSeek
  audit "Relocated first match" [``Applications.Seek.implementationAt]
    ([``Applications.Seek.generic,``Applications.Seek.implementation] ++ localRules)
    [``Header.Linked,``Library.Search.library,``Applications.Seek.genericAt,``Applications.Seek.instantiatedAt,
     ``Applications.Seek.selectedAt,``Applications.Seek.symbols,``Applications.Seek.locations,
     ``Framework.Sites.function,``Framework.definition,``Framework.Part.formal,``Framework.Part.binding,
     ``Applications.Seek.Operations.traverse,``Step] excludeSeek
  checkSeekClients seekModules priorSearch bounded executions isolated excludeSeek
  let ownerModules := [`Theseus.Applications.OwnerModel,`Theseus.Applications.OwnerEffects,
    `Theseus.Applications.OwnerInvariants,`Theseus.Applications.OwnerBasic,
    `Theseus.Applications.OwnerEnd,`Theseus.Applications.OwnerNested,
    `Theseus.Applications.OwnerMove,`Theseus.Applications.OwnerLifetime,
    `Theseus.Applications.OwnerCreate,`Theseus.Applications.Owner]
  let ownerData := [`Theseus.Library.Unique.Library,`Theseus.Library.Unique.Spec,
    `Theseus.Library.Unique.Leave,`Theseus.Library.Unique.Cleanup,
    `Theseus.Library.Unique.Scope,`Theseus.Library.Unique.Account,
    `Theseus.Library.Unique.Flow,`Theseus.Library.Unique.Destroy,
    `Theseus.Library.Unique.Construct,`Theseus.Library.Unique.Apply,
    `Theseus.Library.Unique.Contract,`Theseus.Library.Unique.Target,
    `Theseus.Library.Unique.Public,`Theseus.Library.Unique.Asset,
    `Theseus.Library.Unique.Automatic,`Theseus.Library.Unique.Move,
    `Theseus.Library.Unique.Publish,`Theseus.Library.Unique.Transfer,
    `Theseus.Library.Unique.Record,`Theseus.Library.Unique.Layout]
  let ownerForbidden := header.moduleNames.toList.filter fun m =>
    (`Theseus.Library.Unique).isPrefixOf m && !ownerData.contains m
  importBarrier ownerModules (`Theseus.Applications.OwnerCompat :: ownerForbidden)
  clientBoundary (`Theseus.Applications.OwnerCompat :: ownerModules)
  let oldOwner := bounded ++ executions ++ [`Theseus.Library.Unique.concrete,`Theseus.Library.Unique.implementation,
    `Theseus.Library.Unique.move_spec,`Theseus.Library.Unique.empty_spec,
    `Theseus.Library.Unique.adopt_spec,`Theseus.Library.Unique.assign_spec,
    `Theseus.Library.Unique.self_spec,`Theseus.Library.Unique.get_spec,
    `Theseus.Library.Unique.release_spec,`Theseus.Library.Unique.reset_spec,
    `Theseus.Library.Unique.destroy_spec,`Theseus.Library.Unique.get,
    `Theseus.Library.Unique.release,`Theseus.Library.Unique.reset,
    `Theseus.Library.Unique.assign,`Theseus.Library.Unique.assign_self,
    `Theseus.Library.Unique.empty,`Theseus.Library.Unique.adopt,
    `Theseus.Library.Unique.move,`Theseus.Library.Unique.destroy,
    `Theseus.Library.Unique.Inside,`Theseus.Library.Unique.Source,
    `Theseus.Library.Unique.Client,`Theseus.Library.Unique.programA,
    `Theseus.Library.Unique.programB,`Theseus.Library.Unique.witnessA,
    `Theseus.Library.Unique.witnessB,`Theseus.Library.Unique.verifiedA,
    `Theseus.Library.Unique.verifiedB]
  for mod in header.moduleNames, data in header.moduleData do
    if ownerModules.contains mod then
      audit s!"Independent pointer owner {mod}" (data.constants.toList.map (·.name)) oldOwner [] isolated
  audit "Nine linked pointer operations" [``Applications.Owner.implementation] oldOwner
    [``Library.Unique.Spec,``Library.Unique.library,``Applications.Owner.representation,
     ``Framework.FieldEffect.ordinary,``Framework.OrdinaryEffect.changed,``Framework.MethodBody.saveField,
     ``Framework.MethodBody.returnField,``Framework.MethodBody.writeField,``Framework.MethodBody.delete,
     ``Framework.MethodBody.retSaved,``Framework.InMethod.compareRoots,``Framework.Nested.unary,
     ``Framework.InMethod.skip,``Framework.InMethod.braced,``Framework.FramedEffect.atReceiver,
     ``Framework.Destination.build,``Framework.Destination.Reserved.beginRecord,
     ``Framework.Destination.Reserved.install,``Framework.Destination.Reserved.register,
     ``Framework.Destination.otherInput,``Framework.Destination.pointerInput,
     ``Framework.Expired.revoke,``Framework.ScalarMember.Live.discharge,``Framework.ScalarMember.finalizer,
     ``Library.Unique.handle.create,``Library.Unique.handle.create_move,``Library.Unique.handle.move,
     ``Library.Unique.handle.transfer,``Indexed.heap.exchange,``Header.Linked.function] isolated
  audit "Launch interface at every link" [``Applications.Owner.exactType,``Applications.Owner.sameRepresentation]
    (bounded ++ executions ++ [`Theseus.Library.Unique.implementation,`Theseus.Library.Unique.move_spec,
      `Theseus.Library.Unique.get_spec,`Theseus.Library.Unique.release_spec,`Theseus.Library.Unique.reset_spec])
    [``Applications.Owner.implementation,``Library.Unique.concrete] isolated
  checkOwnerClients ownerModules ownerForbidden oldOwner isolated
  checkQueue bounded executions isolated
  checkMatched (bounded ++ executions ++ [``adequacy]) isolated
  checkRecovery bounded executions isolated
  checkCircular bounded executions isolated
  -- Grow is copy_and_grow. Growth constructs the separate temporary
  -- used by that method. Only the former is being replaced.
  let priorGrowth := header.moduleNames.toList.filter fun mod =>
    let name := mod.toString
    (name.startsWith "Theseus.Library.Mini.Grow" && !name.startsWith "Theseus.Library.Mini.Growth" &&
      ![`Theseus.Library.Mini.GrowModel,`Theseus.Library.Mini.GrowInput,`Theseus.Library.Mini.GrowAPI].contains mod) ||
    (name.startsWith "Theseus.Library.Mini.Copy" &&
      ![`Theseus.Library.Mini.CopyBudget,`Theseus.Library.Mini.CopyCredits].contains mod) ||
    name.startsWith "Theseus.Library.Mini.Commit" ||
    name.startsWith "Theseus.Library.Mini.Client" || name.startsWith "Theseus.Library.Mini.History" ||
    [`Theseus.Library.Mini.Implementation,`Theseus.Library.Mini.Program,`Theseus.Library.Mini.Results,
     `Theseus.Library.Mini.Witness].contains mod
  let growthModules := header.moduleNames.toList.filter ((`Theseus.Applications.Growth).isPrefixOf ·)
  importBarrier growthModules priorGrowth
  let mut growthAux := []
  let mut growthDecls : Std.HashMap Name ConstantInfo := {}
  for mod in header.moduleNames, data in header.moduleData do
    if growthModules.contains mod then
      for c in data.constants do
        growthAux := c.name :: growthAux
        growthDecls := growthDecls.insert c.name c
    if mod == `Theseus.Library.Comparison then
      for c in data.constants do growthDecls := growthDecls.insert c.name c
  let mut excludeGrowth := isolated
  for mod in header.moduleNames, data in header.moduleData do
    if priorGrowth.contains mod then
      for c in data.constants do
        -- Equation lemmas of shared definitions can be emitted independently
        -- in both branches. Require identical declarations on both sides.
        if [`Theseus.comparison.match_1.congr_eq_2,`Theseus.binaryValue.match_1.congr_eq_3,
            `Theseus.Library.Mini.Source.receiver.eq_1,`Theseus.Library.Mini.Grow.desired.eq_1,
            `Theseus.Library.Mini.Grow.post.eq_1].contains c.name then
          if let some again := growthDecls[c.name]? then
            if c.type == again.type && c.value? (allowOpaque := true) == again.value? (allowOpaque := true) then
              continue
        excludeGrowth := excludeGrowth.insert c.name
  audit "Copy growth including private helpers" growthAux localRules [] excludeGrowth
  audit "Open copy growth" [``Applications.Rebuild.implementation] localRules
    [``Library.Mini.library,``Header.Linked,``Framework.Definition.link,``Applications.Rebuild.Syntax.find,
     ``Library.Mini.Grow.Spec,``Library.Mini.Growth.success,``Library.Mini.Growth.failure,
     ``Library.Mini.Append.success,``Library.Mini.Append.failed,``Library.Mini.Append.denied,
     ``Library.Mini.destroy,``Library.Mini.Transfer.assign,``Step,``Indexed.Rule.lift,
     ``Framework.While.prove,``Framework.Branch.select,``Framework.Branch.braced,``Framework.Branch.discard,
     ``Framework.Retirement.normal,``Framework.Retirement.raised,``Framework.Retirement.expire,
     ``Framework.settle,``Applications.Rebuild.Scan.loop,``Applications.Rebuild.refund,
     ``Applications.Rebuild.publish_storage] excludeGrowth
  importBarrier [`Theseus.Applications.GrowthLink] (priorGrowth.erase `Theseus.Library.Mini.Program)
  audit "Linked copy growth" [``Applications.Rebuild.measuredGrowth]
    (``Library.Mini.Grow.implementation :: localRules)
    [``Library.Mini.program,``Library.Mini.linked,``Applications.Rebuild.implementation,``Library.Mini.Grow.Spec] isolated
  audit "Replacement at a call" [``Library.Unique.Reset.fresh]
    (localRules ++ [``Library.Unique.library,``Library.Unique.concrete])
    [``Indexed.Invocation.unary_change,``Arguments.call2_after,``Library.Dynamic.new_scalar,
     ``Library.Unique.asset.fresh,``Library.Unique.Reset,``Library.Unique.View.after_new] isolated
  audit "UniqueInt operations" [``Library.Unique.get_spec,``Library.Unique.release_spec,
      ``Library.Unique.reset_spec,``Library.Unique.assign_spec,``Library.Unique.self_spec]
    (localRules ++ [``Library.Unique.programA,``Library.Unique.programB])
    [``Library.Unique.handle.transfer,``Library.Unique.handle.move,``Library.Unique.asset.apart,
     ``Library.Unique.handle.exclusive,``Library.Unique.assign,``Library.Unique.assign_self,
     ``Library.Unique.get,``Library.Unique.release,``Library.Unique.reset,
     ``Memory.relative_roots,``Header.Linked,``Indexed.Rule.lift,``Step] isolated
  for (link, client, other, witness, history) in
    [(``Library.Unique.linkA,``Library.Unique.programA,``Library.Unique.programB,
      ``Library.Unique.witnessA,``Library.Unique.historyA),
     (``Library.Unique.linkB,``Library.Unique.programB,``Library.Unique.programA,
      ``Library.Unique.witnessB,``Library.Unique.historyB)] do
    audit s!"UniqueInt inclusion {link}" [link] (bounded ++ executions ++ [other])
      [``Header.Linked,``Library.Unique.library,client] isolated
    audit s!"UniqueInt disposal {history}" [witness,history]
      [``VerifiedMain,``adequacy,``explore,other]
      [``Library.Execution.completed,client,``AllocationTrace.record_sound,``initial_sound]
  audit "Recursive node ownership" [``Library.IntList.representation.finite,
      ``Library.IntList.representation.acyclic,``Library.IntList.representation.exchange]
    localRules [``Library.IntList.representation.ready,``tickets.valid,``tickets.nodup,
      ``Library.IntList.Chain.finite,``Library.IntList.Edge,``Memory.member,``Memory.load,
      ``Indexed.heap.exchange] isolated
  audit "List tests" [``Library.IntList.empty,``Library.IntList.pop_empty]
    localRules [``Header.Linked,``Eval.pointer_compare,``Library.IntList.Inside.read,``Step] isolated
  audit "Upstream observations" [``Library.Ring.Counts.size_spec,``Library.Ring.Counts.capacity_spec,
      ``Library.Ring.Counts.empty_spec,``Library.Ring.Counts.full_spec]
    (localRules ++ [``Library.Ring.window,``Library.Ring.weighted])
    [``Header.Linked,``Indexed.Method.observer,``Library.Ring.Counts.read,``Indexed.agreement,``Step] isolated
  audit "Upstream observer instance" [``Library.Ring.Example.reached,``Library.Ring.Example.issue,
      ``Library.Ring.Example.empty] [``VerifiedMain,``adequacy,``explore,``Library.Ring.weighted]
    [``Library.Ring.window,``step_sound,``Reaches,``initial]
  audit "Upstream reachability" [``Library.Ring.witnessWindow,``Library.Ring.witnessWeighted]
    [``VerifiedMain,``adequacy,``explore]
    [``Library.Execution.witness,``Library.Ring.window,``Library.Ring.weighted,``initial_sound]
  audit "Lexical ownership" [``Library.Unique.Destroy.leave,``Library.Unique.Cleared.once]
    (localRules ++ [``Library.Unique.library,``Library.Unique.concrete])
    [``Library.Unique.Destroy.all,``Library.Unique.View.away_all,``Library.Unique.View.remaining,
     ``Library.Unique.Flow.trans,``Library.Unique.Flow.exactly_once,``Library.Unique.Cleared.leave,
     ``Memory.actions,``Memory.leave,``Step] isolated
  audit "UniqueInt teardown" [``Library.Unique.destroy_spec]
    (localRules ++ [``Library.Unique.programA,``Library.Unique.programB])
    [``Library.Unique.Destructor.run,``Library.Unique.Destructor.end_path,``Library.Unique.retire,
     ``Indexed.heap.exchange,``Header.Linked,``Indexed.Rule.lift,``Step] isolated
  audit "List release" [``Library.IntList.clear,``Library.IntList.pop_success,
      ``Library.IntList.Ready.clear_exact] localRules
    [``Library.IntList.NodeAt.delete,``Library.IntList.release_node,
     ``Library.IntList.clear_step,``Header.Linked,``Step] isolated
  audit "Upstream element and update" [``Library.Ring.front_ref,
      ``Library.Ring.Counts.increment_back_spec,``Library.Ring.default_pop]
    (localRules ++ [``Library.Ring.window,``Library.Ring.weighted])
    [``Header.Linked,``Library.Ring.increment_back,``Eval.size_inc,``Step] isolated
  audit "Owner constructors" [``Library.Unique.implementation] (localRules ++
      [``Library.Unique.programA,``Library.Unique.programB])
    [``Library.Unique.empty,``Library.Unique.adopt,``Library.Unique.move,``Library.Unique.move_spec,
     ``Library.Unique.handle.create_move,``Library.Unique.Fresh.store,``Library.Unique.Fresh.launch,
     ``Library.Unique.get_spec,``Library.Unique.release_spec,``Library.Unique.assign_spec,
     ``Library.Unique.reset_spec,``Library.Unique.self_spec,``Library.Unique.destroy_spec,
     ``Library.OneField.teardown,``Indexed.heap.exchange,``Header.Linked,``Step] isolated
  let ownerBanned := bounded ++ executions ++ [``Library.Unique.implementation,
    ``Library.Unique.programA,``Library.Unique.programB,``Library.Unique.library,
    ``Library.Unique.concrete,``Library.Unique.Layout,``adequacy]
  audit "Open move construction client" [``Library.Unique.Client.callerA] ownerBanned
    [``Library.Unique.Spec,``Library.Unique.Caller.Complete.verified,
     ``Library.Unique.Adopt.fresh,``Library.Unique.Move.declare,``Library.Unique.Caller.read_get,
     ``Library.Unique.Caller.check_get,``Library.Unique.Destroy.leave,
     ``Library.Unique.Cleared.empty,``Library.Unique.Fresh.issue,``VerifiedMain,``wp] isolated
  audit "Linked move construction" [``Library.Unique.verifiedA]
    (bounded ++ executions ++ [``Library.Unique.programB,``adequacy])
    [``Library.Unique.Client.callerA,``Library.Unique.entryA,``Library.Unique.implementation,
     ``Library.Unique.linkA,``Library.Unique.programA,``VerifiedMain] isolated
  audit "Move construction prefixes" [``Library.Unique.safeA] bounded
    [``Library.Unique.verifiedA,``adequacy,``Step] isolated
  audit "Exact move construction result" [``Library.Unique.exactA] [``explore]
    [``Library.Unique.verifiedA,``Library.Unique.witnessA,``adequacy,``initial_sound]
  audit "List construction and reversal" [``Library.IntList.reverse,
      ``Library.IntList.Build.make,``Library.IntList.construct] localRules
    [``Library.IntList.reverse_step,``Library.IntList.Build.transfer,
     ``Library.IntList.Build.init,``Header.Linked,``Step] isolated
  audit "Upstream normalization" [``Library.Ring.Counts.normalize_spec]
    (localRules ++ [``Library.Ring.window,``Library.Ring.weighted])
    [``Header.Linked,``Library.Ring.normalize,``Library.Ring.modulo,
     ``Library.Ring.Tag.construct,``Library.Ring.Tag.leave,``Arguments.call3_last,``Arguments.evalThree,``Step] isolated
  audit "Owner replacement and transfer"
    [``Library.Unique.Caller.assign,``Library.Unique.Caller.self,``Library.Unique.Caller.take,
     ``Library.Unique.Caller.fresh,``Library.Unique.Caller.clear] ownerBanned
    [``Library.Unique.Spec,``Library.Unique.Spec.readopt,``Library.Unique.Reset.fresh,
     ``Library.Unique.Reset.clear,``Library.Unique.Caller.Context.replace,
     ``Library.Unique.View.away_all,``Library.Unique.Flow.change,``wp] isolated
  audit "Linked list representation" [``Library.IntList.implementation]
    (localRules ++ [``Library.IntList.program])
    [``Library.IntList.construct,``Library.IntList.destroy,``Library.IntList.Destructor.run,
     ``Library.IntList.push,``Library.IntList.reverse,``Library.IntList.pop_success,
     ``Library.IntList.pop_empty,``Library.IntList.clear,``Library.IntList.empty,
     ``Library.IntList.representation.exchange,``Library.IntList.representation.retire,
     ``Header.Linked,``Indexed.heap.exchange,``Step] isolated
  audit "Linked list calls" [``Library.IntList.Trace.run]
    (localRules ++ [``Library.IntList.implementation,``Library.IntList.concrete,
      ``Library.IntList.library,``Library.IntList.program])
    [``Library.IntList.Spec,``Library.IntList.History,``wp] isolated
  audit "Ring head movement" [``Library.Ring.Indices.rotate_spec,``Library.Ring.Indices.advance_spec]
    (localRules ++ [``Library.Ring.window,``Library.Ring.weighted])
    [``Library.Ring.rotate,``Library.Ring.increment_front,``Header.Linked,``Step] isolated
  audit "Open exceptional owner client" [``Library.Unique.Client.callerB] ownerBanned
    [``Library.Unique.Spec,``Library.Unique.Caller.second,``Library.Unique.Caller.Complete.verified,
     ``Library.Unique.Caller.empty,``Library.Unique.Caller.make,``Library.Unique.Caller.check,
     ``Library.Unique.Caller.assign,``Library.Unique.Caller.self,``Library.Unique.Caller.take,
     ``Library.Unique.Caller.fresh,``Library.Unique.Caller.clear,``Library.Unique.Destroy.leave,
     ``Library.Unique.Cleared.survivor,``Library.Catch.issue,``Library.Catch.retire,
     ``Library.Catch.return_value,``Arguments.catchInt,``Arguments.endCaught,``VerifiedMain,``wp] isolated
  audit "Linked exceptional ownership" [``Library.Unique.verifiedB]
    (bounded ++ executions ++ [``Library.Unique.programA,``adequacy])
    [``Library.Unique.Client.callerB,``Library.Unique.entryB,``Library.Unique.implementation,
     ``Library.Unique.linkB,``Library.Unique.programB,``VerifiedMain] isolated
  audit "Exceptional ownership prefixes" [``Library.Unique.safeB] bounded
    [``Library.Unique.verifiedB,``adequacy,``Step] isolated
  audit "Exact exceptional ownership result" [``Library.Unique.exactB] [``explore]
    [``Library.Unique.verifiedB,``Library.Unique.witnessB,``adequacy,``initial_sound]
  audit "MiniVector linkage" [``Library.Mini.linked] (bounded ++ executions)
    [``Header.Linked,``Library.Mini.program,``Library.Mini.library] isolated
  audit "MiniVector reachability" [``Library.Mini.witness] [``VerifiedMain,``explore,``adequacy]
    [``Library.Mini.program,``Library.Execution.witness,``initial_sound]
  audit "Generated owners" [``Library.Unique.Caller.moves] ownerBanned
    [``Library.Unique.Caller.observe_empty,``Library.Unique.Caller.make,``Library.Unique.Caller.move,
     ``Library.Unique.Caller.check,``Library.Unique.Caller.read_return,``Library.Unique.Destroy.leave,
     ``Library.Unique.Spec,``wp] isolated
  audit "Pointer storage" [``Library.Dynamic.PointerArray.new_rule,
      ``Library.Dynamic.PointerArray.delete_rule,``Library.Dynamic.PointerArray.Table.read,
      ``Library.Dynamic.PointerArray.Table.set] localRules
    [``Library.Dynamic.PointerArray.allocate,``Library.Dynamic.PointerArray.delete,
     ``Library.Dynamic.free_typed,``Indexed.eval_index,``Indexed.fresh_region,
     ``Indexed.retire_region,``wp,``Step] isolated
  -- Physical shape and frame effects have no dependency on the old
  -- header translation, syntax adapters, method bodies or caller.
  checkLists bounded executions localRules pairs isolated
  importBarrier [`Theseus.Library.IntList.Client,`Theseus.Library.IntList.Trace]
    [`Theseus.Library.IntList.Implementation,`Theseus.Library.IntList.Methods,
     `Theseus.Library.IntList.Library,`Theseus.Library.IntList.Program,
     `Theseus.Library.IntList.Witness,`Theseus.Library.IntList.Results]
  audit "Two-list early return" [``Library.IntList.Client.verify]
    (bounded ++ executions ++ [``Library.IntList.implementation,``Library.IntList.library,
      ``Library.IntList.program,``Library.IntList.concrete,``adequacy])
    [``Library.IntList.Caller.script,``Library.IntList.Caller.push_left,
     ``Library.IntList.Caller.push_right,``Library.IntList.Caller.clear,
     ``Library.IntList.Caller.reverse,``Library.IntList.Caller.pop,
     ``Library.IntList.Caller.early,``Library.IntList.Caller.leave,``Library.IntList.Caller.exit_one,
     ``Library.IntList.Caller.Complete.verified,``Library.IntList.Spec,``VerifiedMain,``wp] isolated
  audit "Linked list client" [``Library.IntList.verified] (bounded ++ executions ++ [``adequacy])
    [``Library.IntList.Client.verify,``Library.IntList.implementation,
     ``Library.IntList.entry,``Library.IntList.linked,``Library.IntList.program,``VerifiedMain] isolated
  audit "List prefixes" [``Library.IntList.safe] bounded
    [``Library.IntList.verified,``adequacy,``Step] isolated
  audit "List exact result" [``Library.IntList.exact_result] [``explore]
    [``Library.IntList.verified,``Library.IntList.witness,``adequacy,``initial_sound]
  audit "Ring overwrite" [``Library.Ring.push_spec]
    (localRules ++ [``Library.Ring.window,``Library.Ring.weighted])
    [``Library.Ring.Overload.push,``Library.Ring.back_ref,``Library.Ring.Model.push_refines,
     ``Library.Ring.push_update,``Library.Ring.push_changes,``Header.Linked,``Step] isolated
  audit "Applications at reached calls" [``Library.Ring.Reached.window_push,``Library.Ring.Reached.weighted_push]
    [``explore,``VerifiedMain,``adequacy] [``Library.Ring.window,``Library.Ring.weighted,
     ``Library.Ring.Reached.path,``Library.Ring.push_spec,``Indexed.issue_checked,``step_sound]
  audit "No node allocations during reverse" [``Library.IntList.reverse_no_allocation]
    (localRules ++ [``Library.IntList.program])
    [``Library.IntList.reverse_stable,``Library.IntList.reverse_step,``Stable.silent,
     ``Stable,``AllocationTrace.observe,``Step] isolated
  audit "Tracked element and plan permissions" [``Library.Mini.item.read,``Library.Mini.budget.read,
      ``Library.Mini.budget.exchange,``Library.Mini.itemBatch.covers] localRules
    [``tickets.valid,``Library.Mini.Field.slot,``Indexed.heap.exchange,``Indexed.Valid.single,
     ``Indexed.Valid.record] isolated
  audit "Vector delete expression" [``Library.Mini.LiveTable.deallocate] localRules
    [``Library.Dynamic.PointerArray.delete,``Library.Dynamic.free_typed,``Step] isolated
  audit "Vector storage" [``Library.Mini.acquire,``Library.Mini.LiveTable.release,``Library.Mini.Backing.at_result]
    (localRules ++ [``Library.Mini.program])
    [``Library.Mini.allocate,``Library.Dynamic.PointerArray.delete_rule,``Library.Mini.storage.issue,
     ``Library.Dynamic.PointerArray.allocate,``Library.Dynamic.PointerArray.delete,``Step] isolated
  audit "Search linkage" [``Library.Search.linkPointer,``Library.Search.linkCursor] (bounded ++ executions)
    [``Header.Linked,``Library.Search.pointer,``Library.Search.cursor,``Library.Search.library] isolated
  audit "Search witnesses" [``Library.Search.witnessPointer,``Library.Search.witnessCursor]
    [``VerifiedMain,``explore,``adequacy]
    [``Library.Search.pointer,``Library.Search.cursor,``Library.Execution.witness,``initial_sound]
  audit "Ring removal" [``Library.Ring.pop_spec]
    (localRules ++ [``Library.Ring.window,``Library.Ring.weighted])
    [``Library.Ring.pop_front,``Library.Ring.pop_update,``Library.Ring.pop_changes,
     ``Library.Ring.default_pop,``Header.Linked,``Step] isolated
  audit "Reached window removals" [``Library.Ring.Reached.window_pop_first,
      ``Library.Ring.Reached.window_pop_second,``Library.Ring.Reached.window_pop_last]
    [``explore,``VerifiedMain,``adequacy] [``Library.Ring.window,``Library.Ring.Reached.path,
     ``Library.Ring.pop_spec,``Indexed.issue_checked,``step_sound]
  audit "Plan calls and exception transfer" [``Library.Mini.charge_rule]
    (localRules ++ [``Library.Mini.program])
    [``Library.Mini.Charge.definition,``Library.Mini.Charge.success,``Library.Mini.Charge.exception,
     ``Library.Mini.budget.exchange,``Library.Mini.budget.read,``Indexed.eval_subtract,``Indexed.eval_compound,
     ``Library.Catch.issue,``To.raiseInt,``Arguments.propagate,``Indexed.Rule.lift,``Header.Linked,``Step] isolated
  audit "Vector observers" [``Library.Mini.observers,``Library.Mini.representation.exchange]
    (localRules ++ [``Library.Mini.program])
    [``Library.Mini.Backing.at_result,``Library.Mini.Inside.loadData,``Library.Mini.representation.read,``Library.Mini.resources.covers,
     ``Library.Method.observe,``Indexed.heap.exchange,``Header.Linked,``Step] isolated
  audit "Array cursor invalidation" [``Library.Search.reallocate] localRules
    [``Library.Dynamic.new_array,``Library.Dynamic.free_typed,``Library.Dynamic.released_at,
     ``Iter.Live.retired,``Step] isolated
  audit "Iterator operators" [``Library.Search.dereference,``Library.Search.equal,
      ``Library.Search.increment,``Library.Search.unequal] localRules
    [``Library.Method.enter,``Eval.pointer_compare,``Iter.Span.increment,``Iter.Span.dereference,
     ``Library.Search.CursorAt.read,``Arguments.call2,``Step] isolated
  audit "Tracked deletion" [``Library.Mini.Tracked.delete_rule]
    (localRules ++ [``Library.Mini.program])
    [``Library.Mini.Tracked.delete,``Library.Method.Direct.delete,``Library.Method.Direct.destroy,
     ``Library.Mini.Tracked.body,``Library.Mini.Source.trackedDtor_def,``Indexed.eval_increase,
     ``Library.TwoFields.teardown,``Library.TwoFields.release,``Library.Mini.Tracked.exchange,
     ``Indexed.heap.exchange,``Indexed.Rule.lift,``Header.Linked,``Step] isolated
  audit "Vector construction and reserve" [``Library.Mini.constructor,``Library.Mini.noGrowth]
    (localRules ++ [``Library.Mini.program])
    [``Library.Mini.Fresh.construct,``Library.Mini.Fresh.empty_body,``Library.Mini.Created.issue,
     ``Library.Mini.reserve_same,``Library.Mini.reserve_move_same,``Header.Linked,``Step] isolated
  audit "Upstream contract bundle" [``Library.Ring.operations]
    (localRules ++ [``Library.Ring.window,``Library.Ring.weighted])
    [``Library.Ring.query_spec,``Library.Ring.push_spec,``Library.Ring.pop_spec,``Header.Linked,``Step] isolated
  audit "Open upstream exchange" [``Library.Ring.Client.roundtrip,``Library.Ring.Client.overwrite_one,
      ``Library.Ring.Client.overwrite] (localRules ++ [``Library.Ring.library,``Library.Ring.concrete])
    [``Library.Ring.Client.exchange,``Library.Ring.Client.append,``Library.Ring.Client.remove,
     ``Library.Ring.Operations] isolated
  audit "Spatial iterator operators" [``Library.Search.CursorSite.read,``Library.Search.CursorSite.step,
      ``Library.Search.CursorSite.compare,``Library.Search.CursorSite.compare_self] localRules
    [``Library.Search.increment,``Library.Search.dereference,``Library.Search.equal,
     ``Library.Search.unequal,``Indexed.Rule.lift,``Indexed.write,``Step] isolated
  audit "Shared raw traversal" [``Library.Search.Raw.run]
    (localRules ++ [``Library.Search.pointer,``Library.Search.cursor,``Library.Search.library])
    [``Library.Search.launch,``Library.Search.Engine.execute,``Library.Search.Traversal.run,
     ``Library.Search.Raw.start,``Library.Search.Raw.leave,``Library.Search.Raw.increment,
     ``Iter.Span.increment,``Step] isolated
  audit "Tracked construction" [``Library.Mini.Tracked.create_rule]
    (localRules ++ [``Library.Mini.program])
    [``Library.Mini.Tracked.Build.new_value,``Library.Mini.Tracked.Build.new_copy,
     ``Library.Mini.Tracked.Build.failed_scope,``Library.Mini.Tracked.Build.transfer,
     ``Library.Mini.Tracked.Build.abandon,``Library.Mini.Tracked.Build.issue,``Library.Mini.Tracked.Build.publish_failure,
     ``Library.Mini.Charge.success,``Library.Mini.Charge.exception,``Library.TwoFields.teardown,
     ``Library.Catch.issue,``Indexed.Rule.lift,``Step,``Header.Linked] isolated
  audit "Vector removal" [``Library.Mini.removals]
    (localRules ++ [``Library.Mini.program])
    [``Library.Mini.pop,``Library.Mini.clear,``Library.Mini.Tracked.delete,``Library.Mini.usingPlan.exchange,
     ``Library.Mini.Reclaimed.exact,``Library.Mini.releases_once,``Indexed.Rule.lift,``Step,``Header.Linked] isolated
  audit "Template search" [``Library.Search.implementation]
    (localRules ++ [``Library.Search.pointer,``Library.Search.cursor])
    [``Library.Search.generic,``Library.Search.linked,``Library.Search.Selection.layout,
     ``Library.Search.Raw.run,``Library.Search.Objects.run,``Library.Search.Engine.execute,``Library.Search.Traversal.run,
     ``Library.Search.Frame.declare,``Library.Search.Frame.cleanup,``Iter.borrow.slots,``Header.Linked,
     ``Step,``Indexed.Invocation.observed] isolated
  audit "Ring construction" [``Library.Ring.Fresh.exec,``Library.Ring.Fresh.constructed]
    (localRules ++ [``Library.Ring.window,``Library.Ring.weighted])
    [``Library.Ring.Fresh.init_body,``Library.Ring.Fresh.finish,``Library.Ring.Source.assert_power,
     ``Arguments.ctor3_last,``Arguments.evalThree,``Indexed.Range.distance,``Header.Linked,``Step] isolated
  audit "Side-effecting assignment" [``Library.IntList.push_body] localRules
    [``Indexed.assign_after,``Indexed.finish_assign,``Step] isolated
  audit "Vector insertion" [``Library.Mini.Append.implementation]
    (localRules ++ [``Library.Mini.program])
    [``Library.Mini.Append.success,``Library.Mini.Append.denied,``Library.Mini.Append.failed,
     ``Library.Mini.Append.publish,``Library.Mini.Append.rollback,``Library.Mini.Tracked.Build.new_copy,
     ``Library.Mini.Tracked.Build.failed_scope,``Library.Mini.Charge.success,``Library.Mini.Charge.exception,
     ``Library.Mini.usingPlan.exchange,``Library.Catch.issue,``Indexed.finish_assign,``Library.Added.restore,
     ``Library.Method.Returning.unwind,``Indexed.eval_increase,``Step,``Header.Linked] isolated
  audit "Vector destruction" [``Library.Mini.destructor,``Library.Mini.planDestructor]
    (localRules ++ [``Library.Mini.program])
    [``Library.Mini.destroy,``Library.Mini.clear,``Library.Mini.discard,``Library.Mini.VectorLayout.teardown,
     ``Library.Mini.PlanLayout.destroy,``Library.ScalarFields.teardown,``Library.Mini.usingPlan.retire,
     ``Library.Mini.Ready.destroy_exact,``Indexed.Rule.lift,``Step,``Header.Linked] isolated
  audit "Allocation refusal during growth" [``Library.Mini.Growth.failure,``Library.Mini.Growth.failed_scope]
    (localRules ++ [``Library.Mini.program])
    [``Library.Mini.Growth.check,``Library.Mini.Growth.raise,``Library.Mini.Growth.abandon,
     ``Library.Mini.Charge.exception,``Library.Mini.Source.table_def,``Step,``Header.Linked] isolated
  audit "Upstream exclusive borrow" [``Library.Ring.spec]
    (localRules ++ [``Library.Ring.window,``Library.Ring.weighted])
    [``Library.Ring.construct_spec,``Library.Ring.Fresh.exec,``Library.Ring.Fresh.constructed,
     ``Library.Ring.privateTickets.issue,``Library.Ring.privateTickets.retire,``Library.Ring.return_borrow,
     ``Library.Ring.Cleanup.destroy,``Library.Ring.destroy_spec,``Library.Ring.operations,``Step,``Header.Linked] isolated
  audit "Upstream literals" [``Library.Ring.Client.start,``Library.Ring.Client.pushMany]
    (bounded ++ executions ++ [``Library.Ring.library,``Library.Ring.spec,``Library.Ring.concrete,
     ``Library.Ring.window,``Library.Ring.weighted])
    [``Library.Ring.Client.pushLiteral,``Library.Ring.Client.callLiteral,``Library.Ring.Operations,
     ``Library.ScalarTemporary.issue,``Library.ScalarTemporary.retire,``Step] isolated
  audit "Search client" [``Library.Search.Caller.verify]
    (bounded ++ executions ++ [``Library.Search.implementation,``Library.Search.pointer,``Library.Search.cursor,
     ``Library.Search.library,``Library.Search.Raw.run,``Library.Search.Objects.run])
    [``Library.Search.Caller.start,``Library.Search.Caller.use_search,``Library.Search.Caller.leave,
     ``Library.Search.Caller.cleanup,``Library.Search.Caller.reclaimed,``Library.Search.RangeSite.grant,
     ``Library.Search.RangeSite.collect,``Library.Search.Spec.framed,``VerifiedMain,``Step] isolated
  audit "Linked search clients" [``Library.Search.verifiedPointer,``Library.Search.verifiedCursor]
    (bounded ++ executions ++ [``adequacy])
    [``Library.Search.Caller.verify,``Library.Search.implementation,``Library.Search.entryPointer,
     ``Library.Search.entryCursor,``Library.Search.linkPointer,``Library.Search.linkCursor,``VerifiedMain] isolated
  audit "Search prefixes" [``Library.Search.safePointer,``Library.Search.safeCursor] bounded
    [``Library.Search.verifiedPointer,``Library.Search.verifiedCursor,``adequacy,``Step] isolated
  audit "Exact search results" [``Library.Search.exactPointer,``Library.Search.exactCursor] [``explore]
    [``Library.Search.verifiedPointer,``Library.Search.verifiedCursor,``Library.Search.witnessPointer,
     ``Library.Search.witnessCursor,``adequacy,``initial_sound]
  audit "Copy rollback" [``Library.Mini.Copy.rollback,``Library.Mini.Copy.complete,
      ``Library.Mini.Copy.allocation_failure] (localRules ++ [``Library.Mini.program])
    [``Library.Mini.Copy.loop,``Library.Mini.Copy.traverse,``Library.Mini.Copy.step,
     ``Library.Mini.Copy.copy_failure,``Library.Mini.Copy.Passed.balance,``Library.Mini.Copy.Frame.unwind,
     ``Library.Mini.Copy.actions,``Library.Mini.Copy.dropIndex,``Library.Mini.Copy.Frame.dropTemp,
     ``Library.Mini.destroy,``Library.Mini.Ready.destroy_exact,``Library.Mini.Append.success,
     ``Library.Mini.Append.denied,``Library.Mini.Append.failed,``Segment.reorder,``Segment.call2,``Step] isolated
  audit "Temporary growth" [``Library.Mini.Growth.constructor,``Library.Mini.Grow.enter]
    (localRules ++ [``Library.Mini.program])
    [``Library.Mini.Source.grow_def,``Library.Mini.Growth.success,``Library.Mini.Growth.failed_scope,
     ``Library.Mini.Growth.assign_step,``Library.Mini.Growth.issue,``Library.Mini.Growth.result_ready,
     ``Library.Catch.issue,``Indexed.assign_after,``Step,``Header.Linked] isolated
  audit "Vector transfer" [``Library.Mini.Transfer.constructor,``Library.Mini.Transfer.assignment]
    (localRules ++ [``Library.Mini.program])
    [``Library.Mini.Transfer.construct,``Library.Mini.Transfer.moved_exchange,``Library.Mini.Transfer.assign,
     ``Library.Mini.Transfer.self,``Library.Mini.Transfer.owners.exchange,``Library.Mini.discard,
     ``Library.Mini.Source.move_def,``Library.Mini.Source.assign_def,``Indexed.Rule.lift,``Step,``Header.Linked] isolated
  audit "Ring iterator operations" [``Library.Ring.iteratorOps]
    (localRules ++ [``Library.Ring.window,``Library.Ring.weighted])
    [``Library.Ring.deref_spec,``Library.Ring.move_spec,``Library.Ring.compare_spec,``Library.Ring.at_ref,
     ``Library.Ring.Cursor.move,``Library.Ring.Cursor.assert_same,``Library.Ring.Cursor.unequal,
     ``Library.Ring.lend,``Step,``Header.Linked] isolated
  audit "Reference-array links" [``Library.RefArray.linkNumbers,``Library.RefArray.linkObjects,
      ``Library.RefArray.trackedObjects,``Library.RefArray.linked] (bounded ++ executions)
    [``Library.RefArray.objects,``Library.RefArray.numbers,``Library.RefArray.library,
     ``Library.Mini.library,``Header.Linked] isolated
  audit "Reference-array witnesses" [``Library.RefArray.witnessNumbers,``Library.RefArray.witnessObjects]
    [``explore,``adequacy]
    [``Library.RefArray.objects,``Library.RefArray.numbers,``Library.Execution.witness,``initial_sound]
  audit "Reference-array methods" [``Library.RefArray.operations,``Library.RefArray.own.exchange]
    (localRules ++ [``Library.RefArray.objects,``Library.RefArray.numbers,``Library.RefArray.library])
    [``Library.RefArray.size,``Library.RefArray.slot,``Library.RefArray.access,
     ``Library.RefArray.Handles.project,``Indexed.region.exchange,``Step] isolated
  audit "Local tracked lifetimes" [``Library.Mini.LocalPlan.construct,
      ``Library.Mini.LocalTracked.construct,``Library.Mini.LocalTracked.destroy]
    (localRules ++ [``Library.Mini.program])
    [``Library.Mini.Source.planCtor_def,``Library.Mini.Source.trackedCtor_def,
     ``Library.Mini.Tracked.Build.direct_entry_at,``Library.Mini.Tracked.Build.direct_fields,
     ``Library.Mini.Tracked.destroy_record,``Library.Mini.Tracked.body,``Library.TwoFields.teardown,
     ``Library.RecordLocal.finish,``Step,``Header.Linked] isolated
  audit "Growth through prefix rollback" [``Library.Mini.Grow.attempt,``Library.Mini.Grow.no_table,
      ``Library.Mini.Grow.refused_rollback]
    (localRules ++ [``Library.Mini.program])
    [``Library.Mini.Grow.enter,``Library.Mini.Grow.prepare,``Library.Mini.Grow.seed,
     ``Library.Mini.Copy.loop,``Library.Mini.Copy.Frame.unwindFrom,``Library.Mini.Grow.unwind,
     ``Library.Mini.Grow.Dropped.exit,``Library.Mini.Grow.Dropped.rollback,``Step,``Header.Linked] isolated
  audit "Ring iterator lifetime" [``Library.Ring.IteratorResult.iterators]
    (localRules ++ [``Library.Ring.window,``Library.Ring.weighted])
    [``Library.Ring.IteratorResult.endpoint,``Library.Ring.IteratorResult.ctor_body,
     ``Library.Ring.IteratorResult.promote,``Library.Ring.IteratorResult.named_spec,
     ``Library.Ring.IteratorResult.temporary_spec,``Library.Ring.IteratorResult.destroy,
     ``Library.Ring.IteratorResult.release_tickets,``Step,``Header.Linked] isolated
  audit "Generic reference-array algorithm" [``Library.RefArray.implementation]
    (localRules ++ [``Library.RefArray.objects,``Library.RefArray.numbers,``Library.RefArray.library])
    [``Library.RefArray.generic,``Library.RefArray.algorithm,``Library.RefArray.Call.save,
     ``Library.RefArray.Call.write_first,``Library.RefArray.Call.write_last,
     ``Indexed.region.exchange,``Indexed.Rule.lift,``Step] isolated
  audit "Reference-array public history" [``Library.RefArray.Trace.run]
    (localRules ++ [``Library.RefArray.objects,``Library.RefArray.numbers,``Library.RefArray.library,
     ``Library.RefArray.concrete,``Library.RefArray.algorithm,``Library.RefArray.implementation])
    [``Library.RefArray.Trace.invoke,``Library.RefArray.Spec,``Indexed.Rule] isolated
  audit "Wrong plan" [``Library.Mini.Push.mismatch] (localRules ++ [``Library.Mini.program])
    [``Library.Mini.Push.check,``Library.Mini.Push.deny,``Library.Mini.reject_unchanged,``Step,``Header.Linked] isolated
  audit "Reserve and push" [``Library.Mini.Reserve.implementation,``Library.Mini.Push.implementation]
    (localRules ++ [``Library.Mini.program])
    [``Library.Mini.Push.available,``Library.Mini.Push.excessive,
     ``Library.Mini.Push.growth,``Library.Mini.Reserve.short,``Library.Mini.Reserve.excessive,
     ``Library.Mini.Wrapper.call,``Library.Mini.Grow.run,``Library.Mini.Append.stored,``Step,``Header.Linked] isolated
  audit "Reserve with moves" [``Library.Mini.Relocate.implementation]
    (localRules ++ [``Library.Mini.program])
    [``Library.Mini.Relocate.run,``Library.Mini.Relocate.no_table,``Library.Mini.Relocate.preallocate,
     ``Library.Mini.Relocate.move_loop,``Library.Mini.Relocate.allocate_one,``Library.Mini.Relocate.step,
     ``Library.Mini.Relocate.complete,``Library.Mini.Relocate.rollback,``Library.Mini.Relocate.Success.rule,
     ``Library.Mini.Relocate.Failure.rule,``Library.Mini.Ready.replace,``Step,``Header.Linked] isolated
  audit "Weighted and mixed ring clients" [``Library.Ring.Client.callerWeighted,``Library.Ring.Client.Mixed.history]
    (bounded ++ executions ++ [``Library.Ring.window,``Library.Ring.weighted,``Library.Ring.library,
     ``Library.Ring.concrete,``Library.Ring.implementation,``Library.Ring.api])
    [``Library.Ring.Client.verifyWeighted,``Library.Ring.Client.Weighted.fill,``Library.Ring.Client.Weighted.foldAll,
     ``Library.Ring.Client.Weighted.visitAll,``Library.Ring.Client.Weighted.iteration,``Library.Ring.Client.Weighted.exit,
     ``Library.Ring.Client.Weighted.accumulateTerm,``Library.Ring.Client.Weighted.finish,``Library.Ring.Client.readAt,
     ``Library.Ring.Client.moveNext,``Library.Ring.Client.compareEnd,``Library.Ring.Client.Mixed.invoke,
     ``Library.Ring.Client.Scan.execute,``Library.Ring.API,``VerifiedMain,``Step] isolated
  audit "Linked weighted client" [``Library.Ring.verifiedWeighted] (bounded ++ executions ++ [``adequacy])
    [``Library.Ring.Client.callerWeighted,``Library.Ring.implementation,``Library.Ring.linkWeighted,
     ``Library.Ring.Client.entryWeightedBody,``Library.Ring.api] isolated
  audit "Weighted prefixes" [``Library.Ring.safeWeighted,``Library.Ring.onlyWeighted] bounded
    [``Library.Ring.verifiedWeighted,``adequacy,``Step] isolated
  audit "Exact ring results" [``Library.Ring.window_iff,``Library.Ring.weighted_iff] [``explore]
    [``Library.Ring.verifiedWindow,``Library.Ring.verifiedWeighted,``Library.Ring.witnessWindow,
     ``Library.Ring.witnessWeighted,``adequacy,``initial_sound]
  audit "Tracked moves" [``Library.Mini.Tracked.Transfer.assignment,``Library.Mini.Tracked.Transfer.constructor]
    (localRules ++ [``Library.Mini.program])
    [``Library.Mini.Tracked.Transfer.assign,``Library.Mini.Tracked.Transfer.self,
     ``Library.Mini.Tracked.Transfer.branch,``Library.Mini.Tracked.Build.new_move,
     ``Library.Mini.Tracked.reset,``Step,``Header.Linked] isolated
  audit "Copy growth contract" [``Library.Mini.Grow.implementation]
    (localRules ++ [``Library.Mini.program])
    [``Library.Mini.Grow.run,``Library.Mini.Grow.fill,``Library.Mini.Grow.last_failed,
     ``Library.Mini.Grow.last_success,``Library.Mini.Grow.no_table,``Library.Mini.Transfer.Commit.finish,
     ``Library.Mini.Grow.Completed.update,``Library.Mini.Grow.RolledBack.update,
     ``Library.Mini.Copy.loop,``Step,``Header.Linked] isolated
  audit "Generic array caller" [``Library.RefArray.Caller.verify]
    (bounded ++ executions ++ [``Library.RefArray.objects,``Library.RefArray.numbers,``Library.RefArray.library,
     ``Library.RefArray.concrete,``Library.RefArray.algorithm,``Library.RefArray.implementation])
    [``Library.RefArray.Caller.execute,``Library.RefArray.Caller.close,``Library.RefArray.Caller.Pair.run,
     ``Library.RefArray.Caller.exchange_many,``Library.RefArray.Spec,``VerifiedMain,``Step] isolated
  audit "Scalar and tracked array links" [``Library.RefArray.verifiedNumbers,``Library.RefArray.verifiedObjects]
    (bounded ++ executions ++ [``adequacy])
    [``Library.RefArray.Caller.verify,``Library.RefArray.implementation,``Library.RefArray.numberEntry,
     ``Library.RefArray.objectEntry,``Library.RefArray.linkNumbers,``Library.RefArray.linkObjects,
     ``Library.RefArray.Caller.Objects.Context.finish,``Library.RefArray.Caller.Numbers.exit] isolated
  audit "Generic array safety" [``Library.RefArray.safeNumbers,``Library.RefArray.safeObjects] bounded
    [``Library.RefArray.verifiedNumbers,``Library.RefArray.verifiedObjects,``adequacy,``Step] isolated
  audit "Exact array results" [``Library.RefArray.exactNumbers,``Library.RefArray.exactObjects] [``explore]
    [``Library.RefArray.verifiedNumbers,``Library.RefArray.verifiedObjects,``Library.RefArray.witnessNumbers,
     ``Library.RefArray.witnessObjects,``adequacy,``initial_sound]
  audit "Ring endpoints" [``Library.Ring.api] (localRules ++ [``Library.Ring.window,``Library.Ring.weighted])
    [``Library.Ring.end_spec,``Library.Ring.End.invoke,``Library.Ring.End.cleanup,
     ``Library.Ring.IteratorResult.leave,``Library.Ring.iteratorOps,``Step,``Header.Linked] isolated
  audit "Window and generated history" [``Library.Ring.Client.callerWindow,``Library.Ring.Client.verifyHistory]
    (bounded ++ executions ++ [``Library.Ring.window,``Library.Ring.weighted,``Library.Ring.library,
     ``Library.Ring.concrete,``Library.Ring.implementation,``Library.Ring.api])
    [``Library.Ring.Client.verifyWindow,``Library.Ring.Client.Window.save,``Library.Ring.Client.Window.checkEnds,
     ``Library.Ring.Client.pushMany,``Library.Ring.Client.finalPop,``Library.Ring.Client.sweep,
     ``Library.Ring.API,``VerifiedMain,``Step] isolated
  audit "Linked window" [``Library.Ring.verifiedWindow] (bounded ++ executions ++ [``adequacy])
    [``Library.Ring.Client.callerWindow,``Library.Ring.implementation,``Library.Ring.linkWindow,
     ``Library.Ring.Client.entryWindowBody,``Library.Ring.api] isolated
  audit "Window prefixes" [``Library.Ring.safeWindow,``Library.Ring.onlyWindow] bounded
    [``Library.Ring.verifiedWindow,``adequacy,``Step] isolated
  audit "Allocation events" [``AllocationTrace.projection_iff,``AllocationTrace.Projection.fixed,
      ``AllocationTrace.boundary_empty,``AllocationTrace.erasure] (bounded ++ [``initial,``OutcomeOf])
    [``Step,``Reaches,``step_sound,``AllocationTrace.observe,``AllocationTrace.mem_iff] isolated
  audit "Reverse iteration" [``Library.Reverse.exec_body,``Library.Reverse.At.test]
    (bounded ++ executions ++ [``initial,``VerifiedMain,``Library.Reverse.program])
    [``Indexed.eval_subscript,``Indexed.eval_assign,``Indexed.eval_read,``Segment,``Step,
      ``Library.Reverse.Invariant.step,``Library.Reverse.Invariant.test_arithmetic] isolated
  importBarrier [`Theseus.Library.Reverse.Body]
    [`Theseus.Library.Reverse.Program,`Theseus.Library.Reverse.Instance,`Theseus.Library.Reverse.Client]
  audit "Open reversal" [``Library.Reverse.implementation]
    (bounded ++ executions ++ [``initial,``VerifiedMain,``Library.Reverse.program])
    [``Library.Reverse.Spec,``Indexed.wp_call2,``Indexed.wp_while,``Indexed.wp_iteration,
      ``Indexed.slice.exchange,``Indexed.slice.update,``Indexed.Slot.frame,``Indexed.heap.transport,
      ``Library.Reverse.exec_body,``Library.Reverse.Invariant.exit,``Library.Reverse.Frame.exit,
      ``Library.Reverse.invoke_to_loop,``Library.Reverse.Frame.step,``Step] isolated
  importBarrier [`Theseus.Library.Reverse.Client,`Theseus.Library.Reverse.ClientGenerated,
    `Theseus.Library.Reverse.Contract,`Theseus.Logic] [`Theseus.Library.Reverse.Instance,
    `Theseus.Library.Reverse.Program,`Theseus.Library.Reverse.Syntax,`Theseus.Library.Reverse.Steps,
    `Theseus.Library.Reverse.Call,`Theseus.Library.Reverse.Body,`Theseus.Library.Reverse.Link,
    `Theseus.Library.Reverse.Witness,`Theseus.Library.Reverse.Results]
  for client in [``Library.Reverse.Client.caller,``Library.Reverse.Client.generated] do
    audit s!"Reverse caller {client}" [client] ([``Library.Reverse.implementation,
        ``Library.Reverse.program,``Library.Reverse.exec_body,``adequacy] ++ bounded ++ executions)
      [``Library.Reverse.Spec,``Library.Reverse.Client.invoke,``Indexed.Rule.frame,``Indexed.Rule.use,
       ``Indexed.slice.split,``Indexed.slice.join,``Library.Reverse.Client.cleanup,
       ``Indexed.retire_array,``Indexed.fresh_array,``VerifiedMain] isolated
  audit "Reverse link" [``Library.Reverse.verified] (bounded ++ executions ++ [``adequacy])
    [``Library.Reverse.Client.caller,``Library.Reverse.implementation,``Library.Reverse.matches_program,
      ``Library.Reverse.program,``VerifiedMain,``wp] isolated
  audit "Reverse prefixes" [``Library.Reverse.safe] bounded
    [``Library.Reverse.verified,``adequacy] isolated
  importBarrier [`Theseus.Library.Queue.Contract,`Theseus.Library.Queue.Frame,`Theseus.Logic]
    [`Theseus.Library.Queue.Layout,`Theseus.Library.Queue.Library,`Theseus.Library.QueueModel,
      `Theseus.Library.Queue.Access,`Theseus.Library.Queue.Syntax,`Theseus.Library.Queue.Links]
  audit "Abstract method rules" [``Indexed.Method.unary,``Indexed.Method.nullary,``Indexed.Apply.use,
      ``Indexed.View.receiver] (bounded ++ executions ++ [``initial,``VerifiedMain,``adequacy])
    [``Indexed.View,``Indexed.Method,``Indexed.Changes,``Indexed.Rule,``Indexed.wp_call2,
      ``Arguments.call1,``Object.addressOf,``wp,``Step] isolated
  audit "Two queues" [``Library.Queue.Spec.push_frame,``Library.Queue.Spec.pop_frame]
    (bounded ++ executions ++ [``initial,``Library.Queue.Ready,``Library.Queue.library,
       ``Library.Circular.Buffer])
    [``Library.Queue.Spec,``Indexed.Method.unary,``Indexed.Apply.use,``Library.Queue.View.frame,
      ``Library.Queue.View.afterPush,``Library.Queue.View.afterPop] isolated
  audit "Method execution" [``Library.Method.enter,``Library.Method.leave,``Library.Queue.Inside.read]
    (bounded ++ executions ++ [``initial,``VerifiedMain,``adequacy])
    [``Segment,``Step,``bindParam,``Library.Queue.Layout.member,``Indexed.eval_read] isolated
  importBarrier [`Theseus.Library.Queue.ClientMethods]
    [`Theseus.Library.Queue.Layout,`Theseus.Library.Queue.Representation,`Theseus.Library.Queue.Methods,
      `Theseus.Library.Queue.Library,`Theseus.Library.Queue.Links,`Theseus.Library.QueueModel]
  importBarrier [`Theseus.Library.Queue.Methods]
    [`Theseus.Library.Queue.A,`Theseus.Library.Queue.B,`Theseus.Library.Queue.ClientMethods]
  audit "Linked FIFO methods" [``Library.Queue.size_spec,``Library.Queue.push_spec,``Library.Queue.pop_spec]
    (bounded ++ executions ++ [``initial,``VerifiedMain,``adequacy,``Library.Queue.clientA,``Library.Queue.clientB])
    [``Library.Queue.concrete,``Library.Queue.representation,``Library.Queue.fields.ready,
     ``Library.Queue.push_update,``Library.Queue.pop_update,``Library.Queue.push_full,``Library.Queue.pop_empty,
     ``Library.Queue.push_success,``Library.Queue.pop_success,``Library.Queue.size,``Header.Linked.function,
     ``Library.Queue.Source.push_def,``Library.Queue.Source.pop_def,``Library.Queue.Source.size_def,
     ``Library.Circular.Represents.append,``Library.Circular.Represents.advance,``Indexed.Rule.lift,
     ``Indexed.write,``Indexed.slice.update,``Indexed.Changes.write,``Library.Method.enter,``Library.Method.leave] isolated
  audit "FIFO call sites" [``Library.Queue.Client.perform]
    (bounded ++ executions ++ [``Library.Queue.concrete,``Library.Queue.library,``Library.Queue.Ready])
    [``Library.Queue.Spec,``Indexed.Apply.use,``Indexed.Method.unary,``Library.Queue.Client.Test.resume] isolated
  importBarrier [`Theseus.Library.Queue.ClientA] [`Theseus.Library.Queue.ClientB]
  importBarrier [`Theseus.Library.Queue.ClientB] [`Theseus.Library.Queue.ClientA]
  importBarrier [`Theseus.Library.Queue.ClientA,`Theseus.Library.Queue.ClientB,`Theseus.Library.Queue.History,
      `Theseus.Library.Queue.Contract,`Theseus.Logic]
    [`Theseus.Library.Queue.Layout,`Theseus.Library.Queue.A,`Theseus.Library.Queue.B,
     `Theseus.Library.Queue.Library,`Theseus.Library.QueueModel,`Theseus.Library.Queue.Syntax,
     `Theseus.Library.Queue.Implementation,`Theseus.Library.Queue.Representation,
     `Theseus.Library.Queue.Link,`Theseus.Library.Queue.Witness,`Theseus.Library.Execution]
  importBarrier [`Theseus.Library.Queue.Implementation]
    [`Theseus.Library.Queue.A,`Theseus.Library.Queue.B,`Theseus.Library.Queue.Links,
     `Theseus.Library.Queue.ClientA,`Theseus.Library.Queue.ClientB,`Theseus.Library.Queue.Witness]
  audit "FIFO lifecycle" [``Library.Queue.implementation]
    (bounded ++ executions ++ [``initial,``VerifiedMain,``adequacy,``Library.Queue.clientA,``Library.Queue.clientB])
    [``Library.Queue.Spec,``Library.Queue.concrete,``Library.Queue.push_spec,``Library.Queue.pop_spec,
     ``Library.Queue.size_spec,``Library.Queue.construct_spec,``Library.Queue.destroy_spec,
     ``Library.Queue.Source.ctor_def,``Library.Queue.Fresh.exec,``Library.Queue.Fresh.init_body,
     ``Library.Queue.Layout.destroy,``Library.Queue.recordTickets.issue,``Library.Queue.recordTickets.retire,
     ``Library.Queue.return_borrow,``Batch.issue,``Batch.retire,``inventory.issue,``inventory.retire] isolated
  audit "FIFO histories" [``Library.Queue.Trace.run]
    (bounded ++ executions ++ [``initial,``VerifiedMain,``Library.Queue.concrete,``Library.Queue.library])
    [``Library.history,``Library.Fifo.step,``Library.Queue.Spec,``Indexed.Apply.use,``Indexed.Method.unary,
     ``Indexed.Method.nullary,``Indexed.eval_read,``Indexed.Changes.trans,``Step] isolated
  for (caller,proof,safe,link,other) in [
      (``Library.Queue.ClientA.caller,``Library.Queue.verifiedA,``Library.Queue.safeA,``Library.Queue.linkA,``Library.Queue.clientB),
      (``Library.Queue.ClientB.caller,``Library.Queue.verifiedB,``Library.Queue.safeB,``Library.Queue.linkB,``Library.Queue.clientA)] do
    audit s!"Open queue {caller}" [caller]
      (bounded ++ executions ++ [``Library.Queue.concrete,``Library.Queue.library,``adequacy,
        ``Library.Queue.clientA,``Library.Queue.clientB,``Library.Queue.implementation])
      [``Library.Queue.Spec,``VerifiedMain,``Library.Queue.Client.verify,``Library.Queue.Client.perform,
       ``Library.Queue.Client.script,``Library.Queue.Client.sweep,``Library.Reverse.Client.cleanup,
       ``Indexed.retire_array,``Library.Queue.Client.construct,``Library.Queue.Client.destroy] isolated
    audit s!"Queue link {proof}" [proof] (bounded ++ executions ++ [``adequacy,other])
      [``VerifiedMain,``wp,caller,link,``Library.Queue.implementation] isolated
    audit s!"Queue prefixes {safe}" [safe] (other :: bounded) [proof,``adequacy] isolated
  audit "Public source rules"
    [``StmtWP.seq,``StmtWP.ret,``StmtWP.branch,``StmtWP.frame,``ExprWP.frame,``ExprWP.load,``ExprWP.assign,
     ``Call.handle,``Action.bind,``RefSpec.prove,``Source.Body.branch,``Source.Updates.assign,
     ``Source.Updates.inc,``Source.Updates.dec,``Source.Body.retInc,``Source.Body.retPostInc,``Source.Resume.call]
    (bounded ++ executions ++ [``initial,``VerifiedMain,``adequacy])
    [``Triple.frame,``Triple.use,``Triple.lift,``Triple.inspect,``agreement,``write_point,
     ``sequencePost,``returnPost,``exits,``ref_entry,``Eval.assign,``Eval.load,
     ``Eval.preinc,``Eval.dec,``Eval.postinc,``Memory.initScalar_effect,``Memory.reserveLocal_preserves] isolated
  audit "Closed verification" [``VerifiedMain] (bounded ++ executions ++ [``adequacy])
    [``wp,``pre,``Step,``RollbackTrace.observe,``world,``Models,``initial,``allowed] isolated
  audit "Adequacy" [``adequacy] bounded
    [``VerifiedMain,``closed_post,``Theseus.Logic.allocate,``wp_walk,``Iris.pure_soundness,``Iris.laterN_soundness] isolated
  for (proof, program) in [(``reference_bump,``reference),(``many_bump,``bumpMany),
                           (``restore_bump,``restore)] do
    audit s!"Assignment implementation {proof}" [proof] (``prefix_body :: bounded)
      [``bump_body,program,``Eval.assign] isolated
  audit "Prefix implementation" [``prefix_bump] (``bump_body :: bounded)
    [``prefix_body,``bumpManyPrefix,``Eval.preinc,``ref_entry] isolated
  audit "Symbolic loop" [``many_body] (``bump_body :: bounded)
    [``Bump,``ManyProof.Caller.Inv,``To.whileRule,``ManyProof.Caller.preserve] isolated
  let concrete := [``bump_body,``prefix_body,``bumpMany,``bumpManyPrefix,``many_body]
  audit "Loop resource invariant" [``counted_loop] (concrete ++ bounded)
    [``counted_loop_canonical,``CanonicalRefEffect,``RefEffect,``CountEffect,``ManyProof.Caller.InvOwn,``ManyProof.Caller.call_many,
     ``ManyProof.Caller.head_wp,``ManyProof.Caller.body_wp,``ManyProof.Caller.write_count,
     ``ManyProof.Caller.add_local,``ManyProof.Caller.drop_local,``wp_loop_head,``Triple.use,``call_frame] isolated
  audit "Integer callers"
    [``IntClients.ref_start,``IntClients.ref_end,``IntClients.many_via,``IntClients.many_end]
    [``bump_body,``prefix_body,``bumpMany,``bumpManyPrefix,``many_body,``ManyProof.Caller.call_many]
    [``reference,``IntClients.MainSource.Matches,``Arguments.call2,``IntClients.many_count] isolated
  audit "Abstract reference caller" [``reference_client]
    [``bump_body,``prefix_body,``bump_spec,``ref_spec]
    [``BumpSpec,``RefSpec,``Source.Main.call,``Source.Finish.ret,``Triple.use] isolated
  audit "Linked reference" [``reference_verified] bounded
    [``reference_client,``bump_spec,``reference_bump,``Linked.link] isolated
  audit "Shared symbolic loop" [``many_spec] (``bump_spec :: concrete)
    [``LoopSyntax,``counted_loop,``BumpSpec.applyAt,``ManySpec] isolated
  audit "Shared loop caller" [``many_client] (``many_spec :: ``bump_spec :: concrete)
    [``many_client_at,``LoopMainSyntax,``ManySpec,``counted_main,``IntClients.many_via,``IntClients.many_end,
     ``start_two,``Triple.use,``Triple.frame,``agreement] isolated
  let shared := [``Linked.link,``many_client,``many_spec,``bump_spec,``LoopSyntax.check,``LoopMainSyntax.check,
    ``loopMeta,``mainMeta]
  audit "Assignment link" [``bumpMany_verified] [``prefix_body,``bumpManyPrefix]
    ([``assignment_loop,``assignment_main,``assignment_spec,``bump_body] ++ shared) isolated
  audit "Prefix link" [``bumpManyPrefix_verified] [``bump_body,``bumpMany]
    ([``prefix_loop,``prefix_main,``prefix_spec,``prefix_body] ++ shared) isolated
  audit "Symbolic guard" [``Guard.attempt_body] (``bump_body :: bounded)
    [``Bump,``Guard.attempt_link,``Guard.constructor_body,``Guard.destructor_body,``Guard.discharge] isolated
  audit "Guard resources" [``Guard.update_attempt,``Guard.guard_invalidated] bounded
    [``Guard.guardOwn,``Guard.own_guard,``Guard.consume_guard,``write_point,``end_point,``stale] isolated
  audit "Abstract RAII body" [``Guard.attempt_iris]
    [``Guard.constructor_body,``Guard.destructor_body,``bump_body,``Guard.attempt_link]
    [``Guard.ConstructorSpec,``Guard.DestructorSpec,``BumpSpec,``Action.bind,``Action.frame,
     ``Guard.cleanup_path,``To.raiseInt,``Guard.guard_after_bump,``Guard.GuardRep.after_write] isolated
  audit "Guard obligation" [``Guard.destructor_spec] (bounded ++ executions)
    [``Triple.inspect,``Guard.GuardRep,``Guard.ObligationAt,``Guard.consume_guard] isolated
  audit "Guard prefixes" [``Guard.attempt_prefix] bounded
    [``Segment.prefix,``Guard.Attempt,``RollbackTrace.Walk,``Guard.event] isolated
  audit "Restore caller" [``restore_main]
    [``Guard.attempt_body,``Guard.attempt_link,``Guard.constructor_body,``Guard.destructor_body,``bump_body]
    [``Guard.Attempt,``Arguments.call3,``RestoreClient.caught,``RestoreClient.returned] isolated
  audit "Iris restore client" [``restore_client,``restore_entries]
    [``Guard.Attempt,``Guard.attempt_body,``Guard.attempt_link,``Guard.constructor_body,``Guard.destructor_body,
     ``Guard.update_attempt,``bump_body,``restore_main]
    [``Guard.AttemptSpec,``Guard.attempt_cases,``Call.handle,``Triple.use,``call_frame,``start_two,
     ``RestoreClient.calculate,``Source.Reads.add,``Source.Reads.sub,
     ``RestoreClient.increment_permission,``write_point,``agreement,``restore_via,``RestoreClient.caught_from,
     ``RestoreClient.returned_from,``closed_post] isolated
  audit "Linked guard" [``restore_only,``restore_exactly_once] bounded
    [``adequacy,``restore_entries,``Guard.attempt_iris,``Guard.constructor_body,``Guard.destructor_body,
     ``Segment.enterDestructor,``Guard.restore_assignment,``Guard.consume_guard,``Linked.close] isolated
  for proof in [``Counter.inc_spec,``Counter.read_spec] do
    audit s!"Open Counter predicate {proof}" [proof] (bounded ++ executions)
      [``Counter.representation,``Counter.Site.Header,``Triple.inspect,``Counter.CounterRep] isolated
  audit "Counter operations" [``Counter.ctor_spec,``Counter.inc_spec,``Counter.read_spec]
    (bounded ++ executions ++ [``initial,``VerifiedMain,``adequacy,``Counter.advance_client])
    [``Counter.CounterRep,``Counter.Fresh.construct,``Counter.Fresh.establish,``Exec.intField,
     ``Eval.preinc,``Counter.Site.update_resources,``fresh_point,``write_point] isolated
  audit "Abstract advance" [``Counter.advance_client]
    [``Counter.CounterRep,``Counter.Site,``Counter.inc_spec,
     ``Counter.read_spec,``Counter.ctor_spec]
    [``Object.function,``Object.method_then,``Object.return_method,``Object.use_method,``Triple.frame,
     ``Counter.IncSpec,``Counter.ReadSpec,``Counter.AdvanceSpec] isolated
  audit "Counter caller" [``Counter.main_client]
    [``Counter.ctor_spec,``Counter.inc_spec,``Counter.read_spec,``Counter.advance_client]
    [``Counter.CtorSpec,``Counter.AdvanceSpec,``Counter.ReadSpec,``Counter.CounterRep,``Triple.frame,
     ``Counter.Main.construct_c,``Counter.Main.construct_other,``Object.invoke_ref,``Object.add_method,
     ``Counter.Main.both_orders,``Counter.Main.close_scope,``Counter.Main.pop_y,``Counter.Main.pop_other,
     ``Counter.Main.pop_c,``Object.use_method,``end_point] isolated
  audit "Linked counter" [``counter_verified] bounded
    [``Counter.ctor_spec,``Counter.inc_spec,``Counter.read_spec,``Counter.advance_client,
     ``Counter.main_client,``Linked.link] isolated
  let bodies := [``bump_body,``prefix_body,``many_spec,``reference_client,``Guard.attempt_iris,``Counter.advance_client]
  audit "Tutorial caller" [``Tutorial.caller] (``Tutorial.implementation :: bodies)
    [``Tutorial.Spec,``Source.Main.call,``Source.Finish.ret] isolated
  audit "Tutorial link" [``Tutorial.only] bodies
    [``Tutorial.verified,``Tutorial.implementation,``Tutorial.caller,``Linked.close,``RefSpec.prove,
     ``Source.Updates.assign,``Source.Body.ret,``adequacy] isolated
  let inputs := [``reference,``orderFault,``bumpMany,``bumpManyPrefix,``restore,``Theseus.Logic.counter]
  auditTrial `Theseus.Trial ``Trial.BaseFee ``Trial.fee_rep (inputs ++ bodies) executions isolated
  auditTrial `Theseus.Trial.Tariff ``Trial.Tariff.Credit ``Trial.Tariff.credit_rep
    (``Trial.program :: inputs ++ bodies) executions isolated
  auditTrial `Theseus.Trial.Dial ``Trial.Dial.MarkerRep ``Trial.Dial.pack
    (``Trial.Tariff.program :: ``Trial.program :: inputs ++ bodies) executions isolated
    [``Source.Reads.add,``Source.Reads.sub] [``Source.Resume.call,``Memory.reserveLocal_preserves]
  audit "Witness and result modules" isolated.toList [] []
  let noVerify := [``VerifiedMain,``adequacy,``Triple,``Segment,``Theseus.explore,``Theseus.traverse]
  for (witness, program) in [(``Library.Queue.witnessA,``Library.Queue.clientA),
      (``Library.Queue.witnessB,``Library.Queue.clientB),(``Library.Reverse.witness,``Library.Reverse.program),
      (``reference_witness,``reference),(``bumpMany_witness,``bumpMany),
      (``bumpManyPrefix_witness,``bumpManyPrefix),(``counter_witness,``Theseus.Logic.counter),
      (``restore_throw_witness,``restore),(``orderFault_normal,``orderFault),(``overflow_witness,``overflow)] do
    audit s!"Default witness {witness}" [witness] noVerify [program,``initial_sound,``Theseus.run]
  for (witness, program) in [(``restore_return_witness,``restore),(``orderFault_fault,``orderFault)] do
    audit s!"Alternate witness {witness}" [witness] noVerify
      [program,``successors_sound,``run_sound,``Theseus.run]
  audit "Exact restore outcomes" [``restore_exact] []
    [``restore_only,``adequacy,``restore_throw_witness,``restore_return_witness]
  for (result, proof, witness) in [
      (``Library.Queue.exactA,``Library.Queue.verifiedA,``Library.Queue.witnessA),
      (``Library.Queue.exactB,``Library.Queue.verifiedB,``Library.Queue.witnessB),
      (``Library.Reverse.exact_result,``Library.Reverse.verified,``Library.Reverse.witness),
      (``reference_exact,``reference_verified,``reference_witness),
      (``bumpMany_exact,``bumpMany_verified,``bumpMany_witness),
      (``bumpManyPrefix_exact,``bumpManyPrefix_verified,``bumpManyPrefix_witness),
      (``counter_exact,``counter_verified,``counter_witness)] do
    audit s!"Exact result {result}" [result] [] [proof,``adequacy,witness]
  for (proof, fault) in [(``orderFault_unsafe,``orderFault_fault),(``overflow_unsafe,``overflow_witness)] do
    audit s!"Unsafe program {proof}" [proof] [] [fault,``VerifiedMain.outcome,``adequacy]
