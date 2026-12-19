import Theseus.Library.Ring.Contract
import Theseus.Library.Ring.PushRule
import Theseus.Library.Ring.PopRule

/-! Common abstract interface for calls issued while the backing range
is borrowed. The implementation is linked once for all methods. -/
noncomputable section
namespace Theseus.Library.Ring
open Logic Logic.Indexed Circular Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {s : Site} {m : Memory} {q : Buffer Int} {b : Block}

theorem query_segment (link : Header.Linked library p) (op : Query)
    (r : Readable s m q b) :
    Observation p m s.loc op.name (op.answer q.capacity q.count) := by
  cases op with
  | used => exact size link r.receiver r.size
  | limit => exact capacity link r.receiver r.cap
  | empty => exact empty link r.receiver r.size
  | full => exact full link r.receiver r.size r.cap

theorem query_spec (link : Header.Linked library p) (op : Query) : Observe p concrete op := by
  intro s n xs γ m k vs live phase space i order stack hd
  change Live s n m at live
  refine expose_single (xs := xs) live ?_
  intro q b c u rep r
  have path := query_segment link op r.read i order stack vs k hd phase space
  rw [rep.capacity,rep.count] at path
  have change : Changes m (Method.padded m 1) 1 (fun _ => False) := Changes.holes m 1 _
  refine Rule.lift (exit := .value (op.answer n xs.length)) (out := Method.padded m 1) path ?_
  dsimp only [View.afterQuery,concrete,representation]
  iintro ⟨H,A⟩
  imodintro
  isplitl [H]
  · iapply heap_padded _ 1 $$ H
    exact r.layout.receiver.runtime
  isplitr
  · ipureintro
    exact ⟨rfl,rfl,live.stable change,change⟩
  iexists q
  iframe A
  ipureintro
  exact rep

theorem operations (link : Header.Linked library p) : Operations p concrete :=
  ⟨query_spec link,fun form => push_spec form link,pop_spec link⟩

end Theseus.Library.Ring
