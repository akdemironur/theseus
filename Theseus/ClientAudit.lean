import Theseus.ProofAudit
import Theseus.Logic

/-! Shared checks for the regression suite and generated client proofs. -/
namespace Theseus.ProofAudit
open Lean Theseus.Logic

/-- A public tactic elaborates implicit program syntax and memory
arguments. Check that the generated client proof uses a public rule.
Direct Step inversion and private instruction rules belong in that rule.
Source text checks in scripts/audit.py complement this test. -/
def clientBoundary (clients : List Name) : CoreM Unit := do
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

/-- Permitted library and application support for an open ring client. -/
def circularSupport : List Name :=
    [`Theseus.Library.Reverse.ClientArray,`Theseus.Library.Queue.ClientArray,
    `Theseus.Library.Dynamic.Storage,`Theseus.Library.ScalarExit,
    `Theseus.Library.Ring.Public,`Theseus.Library.Ring.Contract,
    `Theseus.Library.Ring.Automatic,`Theseus.Library.Ring.Lifetime,
    `Theseus.Library.Ring.Provision,
    `Theseus.Library.Ring.RecoveryContract,`Theseus.Library.Ring.IteratorContract,
    `Theseus.Library.Ring.Rvalue,`Theseus.Library.Ring.Fold,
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

end Theseus.ProofAudit
