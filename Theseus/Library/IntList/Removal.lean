import Theseus.Library.IntList.Detach

namespace Theseus.Library.IntList
open Logic Logic.Indexed

def popped (m : Memory) (s : Site) (n : Node) (xs : List Node) :=
  Method.padded (detach m s n xs) 2

variable {m : Memory} {s : Site} {n : Node} {xs : List Node} {a : Addr}
  {p : Program} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack}
  {g j : Nat} {b : Block} {v : Value}

theorem Ready.popped (h : Ready m s (n::xs)) : Ready (IntList.popped m s n xs) s xs :=
  h.detach.transport (fun _ mem => Object.holes_at (h.detach.layout.owned mem) _) h.runtime

theorem Ready.pop_freed (h : Ready m s (n::xs)) (own : n.owns j) :
    (IntList.popped m s n xs).blocks[j]? = some none :=
  (Object.holes_at (Array.getElem?_eq_some_iff.mp (h.released own)).choose _).trans (h.released own)

theorem popped.same (lt : j < m.blocks.size) (ne : s.field.block ≠ j) (outside : ¬ n.owns j) :
    (popped m s n xs).blocks[j]? = m.blocks[j]? :=
  (Object.holes_at (show j < (detach m s n xs).blocks.size by simpa using lt) _).trans
    (detach.same ne outside)

theorem popped.retired (lo : m.blocks.size ≤ j) (hi : j < (popped m s n xs).blocks.size) :
    (popped m s n xs).blocks[j]? = some none :=
  (Changes.holes (detach m s n xs) 2 (fun _ => False)).retired j (by simpa using lo) hi

theorem Ready.output (h : Ready m s xs) (away : ¬footprint s xs a.block) (w : Value) :
    Ready (put m a b w) s xs := by
  refine h.transport ?_ h.runtime
  intro j own
  have ne : a.block ≠ j := by rintro rfl; exact away own
  simp [put,ne]

end Theseus.Library.IntList
