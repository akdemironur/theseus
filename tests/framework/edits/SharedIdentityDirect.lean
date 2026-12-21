import ReuseReset
import Rejection

/-! Independent specialized rejection paths for the same changed destructor.
The map reads its source. Replay extracts the call from its saved plan. -/
namespace SharedIdentity.Specialized
open Theseus Theseus.Framework Theseus.Framework.Revalidate
open OwnerDestroy OwnerReset.Replay

theorem rejectMap :
    ¬ Transport.Realization ShiftTest.b.action Pair.Rejection.leaky Pair.ab ShiftTest.destroy := by
  intro move
  have bodies := congrArg (fun rows => rows.head?.map Func.body) move.source.rows
  change some Stmt.skip = some ShiftTest.bOriginal.fn.body at bodies
  cases bodies

theorem rejectReplay (args : Args) :
    ¬ Plan.Matches (world args Pair.Rejection.leaky) (prior args) := by
  intro now
  have first := (destructor now).first
  have body := congrArg (fun f => f.map Func.body) first
  change some Stmt.skip = some dropB.fn.body at body
  cases body

#print axioms rejectMap
#print axioms rejectReplay
end SharedIdentity.Specialized
