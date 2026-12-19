import Theseus.Library.Unique.Reset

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

private def tail (s : Site) (k : Code) :=
  Instr.drop :: .destroyMembers (.loc s.loc) :: .barrier :: k

private theorem first (link : Header.Linked library p) (h : Ready m s q)
    (room : m.blocks.size + 1 ≤ 2^31) :
    Segment p (.live (.destroy dtorName (.loc s.loc) :: k) vs m)
      (.live (.exec Source.destroy.body :: .endCall dtorName .void :: .barrier :: tail s k)
        vs (Method.frame cls s.loc .none (during m s))) [.entered ⟨s.loc,0,dtorName⟩] := by
  have storage : m.storageAt s.loc = .ok s.header := by
    simp [Memory.storageAt,Site.loc,h.layout.nz,h.layout.header]
  have beginLife : m.beginDestruction (.loc s.loc) = .ok (during m s) := by
    simp only [Memory.beginDestruction,storage,Bind.bind,Except.bind]
    rfl
  have valid : missingReplacement m (.loc s.loc) = none := by
    simp [missingReplacement,Site.loc,h.layout.header,Site.header]
  have address : (during m s).address (.loc s.loc) = .ok (.ptr s.loc) := by
    simp only [Memory.address,(active h.layout).element]
    rfl
  have noexcept : p.funcs.any (fun f => f.name == dtorName && f.nonThrowing) = true :=
    List.any_eq_true.mpr ⟨_,List.mem_of_find?_eq_some (Source.destroy_def link),rfl⟩
  have enter := Method.enterFunction_eq (arg := .none) (a := s.loc) (cls := cls)
    (fn := dtorName) (result := .void) (code := Source.destroy.body) (barrier := true)
    (m := during m s) (setup := []) (k := tail s k) (vs := vs) (Source.destroy_def link)
    h.runtime (by rw [size]; exact room) trivial (active h.layout).recordName
  refine Segment.one ?_ ?_
  · change [autoDestroy p dtorName (.loc s.loc) k vs m] = _
    simp only [autoDestroy,valid,destroyObject,show dtorName.isEmpty = false by rfl,
      Bool.false_eq_true,↓reduceIte,beginLife,noexcept,address,Bind.bind,Except.bind]
    change [(match enterFunction p dtorName (.ptr s.loc :: Method.Arg.none.values)
      (tail s k) vs (during m s) [] with
      | .ok u => u
      | .error f => .final (.fault f))] = _
    rw [enter]
    rfl
  · have lt : s.root < (during m s).blocks.size := by
      rw [size]; exact Nat.lt_trans h.layout.before h.layout.bound
    have root : (Method.frame cls s.loc .none (during m s)).blocks[s.root]? =
        some (some (ending s)) := (Method.prior (arg := .none) lt).trans (header h.layout)
    unfold Site.loc at root
    simp only [RollbackTrace.observe,Site.loc,h.layout.header,root]
    rfl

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
