import Theseus.Logic.CertifiedMethod
import Theseus.Logic.MethodArgument
import Theseus.Logic.CtorArguments
import Theseus.Logic.JoinedCall
import Theseus.Logic.RegionExchange
import Theseus.Logic.OrdinaryEval
import Theseus.Logic.Assignment
import Theseus.Logic.CtorArguments
import Theseus.Logic.SliceDistance
import Theseus.Logic.TemplateInvocation
import Theseus.Logic.Compound
import Theseus.Logic.IteratorRules
import Theseus.Logic.Normal
import Theseus.Logic.ObservedInvocation
import Theseus.Logic.WordSegment
import Theseus.Logic.SizeArithmetic
import Theseus.Logic.Observer
import Theseus.Logic.PointerTest
import Theseus.Logic.BatchAgreement
import Theseus.Logic.Invocation
import Theseus.Logic.Transfer
import Theseus.Logic.Batch
import Theseus.Logic.IndexedMethod
import Theseus.Logic.IndexedLoop
import Theseus.Logic.SliceExchange
import Theseus.Logic.ArrayOwnership
import Theseus.Logic.IndexedRules
import Theseus.Logic.Subscript
import Theseus.Logic.Ownership
import Theseus.Logic.MainMode
import Theseus.Logic.LoopSyntax
import Theseus.Logic.CounterAPI
import Theseus.Logic.Exits
import Theseus.Logic.GuardLocal
import Theseus.Logic.PreInc
import Theseus.Run

/-! Public C++ proof rules. Implementation proofs, linked clients and
execution witnesses live in separate modules. The interpreter does not
import this module. See docs/LogicTutorial.md for a complete example. -/
