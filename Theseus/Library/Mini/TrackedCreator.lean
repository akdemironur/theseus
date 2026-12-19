import Theseus.Library.Mini.TrackedIssue

namespace Theseus.Library.Mini.Tracked
open Logic Logic.Indexed

theorem create_rule {p : Program} (link : Header.Linked library p) :
    Create p concrete concretePlan Members where
  direct := by
    intro γ m q b z s t e arg live room read ref k vs
    let f : Build := ⟨m,q,z⟩
    refine Rule.inspect (Build.read (m := m) (q := q) (b := b) live) ?_
    intro plan
    exact Rule.lift (out := f.allocated.enter) (exit := .value (.ptr f.x.loc)) (word := [])
      (Build.new_value (f := f) (s := s) (t := t) link plan room read ref k vs)
      (Build.publish_direct (f := f) plan)
  copy := by
    intro γ m q b src s t e k vs live source ok available room read ordinary
    let f : Build := ⟨m,q,src.value⟩
    refine Rule.inspect (Build.read (m := m) (q := q) (b := b) live) ?_
    intro plan
    exact Rule.lift (out := (f.adjusted b).allocated.enter) (exit := .value (.ptr f.x.loc)) (word := [])
      (Build.new_copy (f := f) (s := s) (t := t) link plan source rfl ok available room read ordinary)
      (Build.publish_copy (f := f) plan)
  failed := by
    intro γ m q b src s t e k vs rest live source zero room read ordinary safe next
    let f : Build := ⟨m,q,src.value⟩
    refine Rule.inspect (Build.read (m := m) (q := q) (b := b) live) ?_
    intro plan
    exact Rule.lift (out := f.failed) (exit := .raised f.ex) (word := [])
      (Build.failed_scope (f := f) (s := s) (t := t) link plan source rfl zero room read ordinary safe next)
      (Build.publish_failure (f := f) plan)

theorem restored_dead {m : Memory} {j : Nat} (lo : m.blocks.size ≤ j) (hi : j < m.blocks.size+5) :
    (restored m).blocks[j]? = some none := by
  simp only [restored,Dynamic.install,Object.holes,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

theorem restored_old {m : Memory} {j : Nat} (lt : j < m.blocks.size) :
    (restored m).blocks[j]? = m.blocks[j]? := by
  simp only [restored,Dynamic.install,Object.holes,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

theorem restored_source {m : Memory} {q : Plan} {src : Item} (h : Members m q src) :
    Members (restored m) q src := h.transport (fun _ _ => restored_old) h.payload.runtime

end Theseus.Library.Mini.Tracked
