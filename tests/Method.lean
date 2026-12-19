import Theseus.Library.Method
import Theseus.Library.Queue.Automatic

/-! Distinguish a value parameter's private cell from a borrowed reference. -/
open Theseus Theseus.Library Theseus.Library.Method

example (m : Memory) (a d : Addr) :
    (body "Q" a (.ref "out" d) m).lookup "out" = .ok (.loc d) := Method.ref

example (m : Memory) (a : Addr) (x : Int) :
    (body "Q" a (.val "v" x) m).blocks.size = m.blocks.size + 2 := by
  simp [body,frame,Memory.enter,Arg.attach]

example (m : Memory) (a d : Addr) :
    (body "Q" a (.ref "out" d) m).blocks.size ≠ m.blocks.size + 2 := by
  simp [body,frame,Memory.enter,Arg.attach]

example (m : Memory) : ¬ (Arg.ref "out" .null).valid m := by
  simp [Arg.valid,Memory.element,Memory.storageAt,Addr.null]

example (x : Int) : ¬ (Arg.val "this" x).distinct := by simp [Arg.distinct]

example (f : Queue.Fresh) :
    f.destination.blocks[f.site.root]? = some (some f.reserved) := by
  simp [Queue.Fresh.destination,Queue.Fresh.site]

example (f : Queue.Fresh) : f.destination.lookup f.id = .ok (.loc f.site.loc) := by
  simp [Queue.Fresh.destination,Queue.Fresh.named,Memory.lookup,List.lookup]
  rfl
