import Theseus.Library.Mini.TrackedCreator
import Theseus.Library.Mini.Links

open Theseus Theseus.Logic Theseus.Library Theseus.Library.Mini

example : Tracked.Create program Tracked.concrete concretePlan Tracked.Members :=
  Tracked.create_rule linked

example {m : Memory} {q : Plan} {src : Item} (borrow : Tracked.Members m q src) :
    Tracked.Members (Tracked.restored m) q src :=
  Tracked.restored_source borrow

example (m : Memory) (q : Plan) (z : Int) :
    ¬ ItemAt (Tracked.restored m) q (Tracked.fresh m z) := by
  intro claimed
  have live := claimed.layout.direct.present
  have dead := Tracked.restored_dead (m := m) (j := m.blocks.size) (by omega) (by omega)
  simp [Tracked.fresh,Item.loc,dead] at live

example (m : Memory) :
    (Tracked.restored m).blocks[m.blocks.size+5]? = some (some (Dynamic.Rollback.errorBlock 72)) := by
  have found := Dynamic.installed {m with blocks := Object.holes m.blocks 5} (Dynamic.Rollback.errorBlock 72)
  simpa [Object.holes,Tracked.restored] using found
