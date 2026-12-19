import Theseus.Library.Unique.Reset
import Theseus.Library.OneField

/-! Enter the explicit destructor exactly once. Its body runs with a
destroying class object and a live pointer field. On normal return only
the scalar target and private receiver have expired. -/
namespace Theseus.Library.Unique
open Logic Logic.Indexed

namespace Destructor

def ending (s : Site) := {s.header with phase := Phase.destroying}

def during (m : Memory) (s : Site) :=
  {m with blocks := m.blocks.setIfInBounds s.root (some (ending s))}

def after (m : Memory) (s : Site) (q : Point) :=
  Method.padded (dispose (during m s) q) 1

variable {m : Memory} {s : Site} {p : Program} {q : Point} {k : Code} {vs : Stack}

theorem header (l : Layout m s) : (during m s).blocks[s.root]? = some (some (ending s)) := by
  have lt := (Array.getElem?_eq_some_iff.mp l.header).choose
  simp [during,lt]

theorem size (m : Memory) (s : Site) : (during m s).blocks.size = m.blocks.size := by
  simp [during]

theorem active (l : Layout m s) : Active (during m s) s .destroying := by
  refine ⟨.inr rfl,?_⟩
  simp [Memory.element,Memory.storageAt,Site.loc,l.nz,header l,ending,Site.header]

theorem retained (h : Ready m s q) : Target (during m s) q := by
  refine h.target.transport ?_
  intro j eq _
  have ne : s.root ≠ j := fun e => h.not_owned _ (.inl e.symm) eq
  simp [during,ne]

private theorem inside (h : Ready m s q) :
    Inside (localMem s .none (during m s)) s q .destroying := by
  have field : Slot (during m s) s.field (s.image q) 0 (.ptr .int) .live (ptr q) :=
    h.cell.transport (by simp [during,Site.field,Nat.ne_of_lt h.layout.before]) h.runtime
  have lt : s.root < (during m s).blocks.size := by
    rw [size]
    exact Nat.lt_trans h.layout.before h.layout.bound
  refine ⟨⟨.inr rfl,?_⟩,Method.slot field,Method.receiver trivial (by rw [size]; exact h.nz)⟩
  have root : (localMem s .none (during m s)).blocks[s.root]? = some (some (ending s)) :=
    (Method.prior lt).trans (header h.layout)
  unfold Site.loc at root
  simp [Memory.element,Memory.storageAt,Site.loc,h.layout.nz,root,ending,Site.header]

def single (s : Site) : OneField.Site := ⟨cls,s.id,"d0",s.root,s.member⟩

private theorem first (link : Header.Linked library p) (h : Ready m s q)
    (room : m.blocks.size + 1 ≤ 2^31) :
    Segment p (.live (.destroy dtorName (.loc s.loc) :: k) vs m)
      (.live (.exec Source.destroy.body :: .endCall dtorName .void :: .barrier :: OneField.tail (single s) k)
        vs (Method.frame cls s.loc .none (during m s))) [.entered ⟨s.loc,0,dtorName⟩] := by
  exact OneField.enter (s := single s) (body := Source.destroy.body) (name := dtorName)
    (Source.destroy_def link) rfl h.layout.nz h.layout.header h.runtime room

theorem run (link : Header.Linked library p) (h : Ready m s q)
    (room : m.blocks.size + 1 ≤ 2^31) :
    Segment p (.live (.destroy dtorName (.loc s.loc) :: k) vs m)
      (.live (.destroyMembers (.loc s.loc) :: .barrier :: k) vs (after m s q))
      [.entered ⟨s.loc,0,dtorName⟩] := by
  have step : Exec p (Source.dispose "25:27" "25:34") (localMem s .none (during m s))
      (localMem s .none (dispose (during m s) q)) := by
    rw [← (retained h).dispose_local]
    exact Exec.discard ((retained h).inside.delete ((inside h).read "25:34"))
  refine (first link h room).trans (w := []) ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  refine (step _ _).trans ((finish_void (fn := dtorName) (by decide)).trans ?_)
  exact Segment.one rfl rfl

end Destructor
end Theseus.Library.Unique
