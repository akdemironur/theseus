import Theseus.Library.Unique.Guard

/-! In the taken branch of move assignment the receiver is evaluated
first. The nested release then clears the source before reset disposes
of the old destination. Both calls return through noexcept barriers. -/

namespace Theseus.Library.Unique
open Logic Logic.Indexed

def branchMem (s d : Site) (m : Memory) := (localMem s (moved d) m).enter

def movedMem (m : Memory) (s d : Site) (q r : Point) :=
  set (dispose (set m d r none) q) s q r

variable {m : Memory} {s d : Site} {p : Program} {q r : Point} {k : Code} {vs : Stack}

theorem branch_size (s d : Site) (m : Memory) :
    (branchMem s d m).blocks.size = m.blocks.size + 1 := by
  simp [branchMem,localMem,moved,Method.frame,Method.Arg.attach,Memory.enter]

private theorem branch_write (s d : Site) {u : Site} {t : Point} (v : Point)
    (cell : Slot m u.field (u.image t) 0 (.ptr .int) .live (ptr t)) :
    set (branchMem s d m) u t v = branchMem s d (set m u t v) := by
  have change := Method.put_body (cls := cls) (a := s.loc) (arg := moved d) (z := ptr v) cell
  exact congrArg Memory.enter change

private theorem branch_dispose (s d : Site) (target : Target m q) :
    dispose (branchMem s d m) q = branchMem s d (dispose m q) := by
  have change := target.dispose_local (s := s) (arg := moved d)
  cases q <;> exact congrArg Memory.enter change

private theorem padded_dispose (target : Target m q) :
    dispose (Method.padded m 2) q = Method.padded (dispose m q) 2 := by
  cases q with
  | none => rfl
  | some j =>
    obtain ⟨_,a,_⟩ := target
    have lt := (Array.getElem?_eq_some_iff.mp a.present).choose
    simp (disch := omega) [dispose,Dynamic.released,Method.padded,Object.holes,
      Array.setIfInBounds,Array.set_push,lt,Nat.lt_succ_of_lt lt,Nat.lt_succ_of_lt (Nat.lt_succ_of_lt lt)]

private theorem padded_write (v : Point)
    (cell : Slot m s.field (s.image q) 0 (.ptr .int) .live (ptr q)) :
    set (Method.padded m 2) s q v = Method.padded (set m s q v) 2 := by
  have lt := (Array.getElem?_eq_some_iff.mp cell.present).choose
  simp (disch := omega) [set,put,Method.padded,Object.holes,Array.setIfInBounds,Array.set_push,lt,Nat.lt_succ_of_lt lt,Nat.lt_succ_of_lt (Nat.lt_succ_of_lt lt)]

private theorem combine (dst : Ready m s q) (src : Ready m d r) (ne : s.root ≠ d.root) :
    resetMem (releaseMem (branchMem s d m) d r) s q r =
      Method.padded (branchMem s d (movedMem m s d q r)) 4 := by
  have D := dst.frame src.layout ne r none
  have inside : Ready (branchMem s d (set m d r none)) s q := D.local_ready.enter
  unfold resetMem releaseMem movedMem
  rw [branch_write s d none src.cell,padded_dispose inside.target,
    padded_write r inside.disposed_cell,branch_dispose s d D.target,
    branch_write s d r D.disposed_cell]
  rfl

private theorem branch_receiver (h : Ready m s q) :
    Eval p (.unary (Source.info "12:25" (.ptr ty)) "&" false (Source.objectAt "12:25"))
      (branchMem s d m) (.ptr s.loc) (branchMem s d m) := by
  have layout : Ready (branchMem s d m) s q := h.local_ready.enter
  have localSelf := (h.inside (arg := moved d) (by change "d3" ≠ "this"; decide)).receiver
  obtain ⟨a,name,ptr⟩ := localSelf
  have self : Receiver (branchMem s d m) s := ⟨a,name,ptr⟩
  exact Object.addressOf (Eval.dereference (self.self _) layout.layout.active.designate)
    layout.layout.address

theorem release_at {pos id : String} (link : Header.Linked library p) (h : Ready m d r)
    (lookup : m.lookup id = .ok (.loc d.loc))
    (phase : dispatchPhase m (.loc d.loc) k = .loc d.loc)
    (room : m.blocks.size + 2 ≤ 2^31) :
    To p (.live (.eval (Source.releaseAt pos id) :: k) vs m)
      (.live k (ptr r :: vs) (releaseMem m d r)) := by
  refine Arguments.call1.trans ?_
  refine ((Object.addressOf (Eval.var lookup) h.layout.address) _ _).trans ?_
  exact release link h rfl phase room

theorem transfer (link : Header.Linked library p) (dst : Ready m s q) (src : Ready m d r)
    (ne : s.root ≠ d.root) (ordinary : Object.Ordinary k) (room : m.blocks.size + 5 ≤ 2^31) :
    To p (.live (.exec (.eval Source.transfer) :: k) vs (branchMem s d m))
      (.live k vs (Method.padded (branchMem s d (movedMem m s d q r)) 4)) := by
  let mid := branchMem s d m
  let after := releaseMem mid d r
  have target : Ready mid s q := dst.local_ready.enter
  have fromOther : Ready mid d r := src.local_ready.enter
  have step : Ready after s q := (target.frame fromOther.layout ne r none).padded 2
  have method : isMethod p resetName = true := by simp [isMethod,Source.reset_def link]; exact .inr rfl
  have size : mid.blocks.size = m.blocks.size + 1 := branch_size ..
  have lookup : mid.lookup "d3" = .ok (.loc d.loc) := by
    simp [mid,branchMem,localMem,Method.frame,Method.scope,Method.Arg.names,moved,
      Memory.enter,Memory.lookup]; rfl
  refine To.step (u := .live (.eval Source.transfer :: .drop :: k) vs mid) rfl rfl ?_
  refine (method_one method).trans ?_
  refine (branch_receiver dst _ _).trans ?_
  refine (release_at (k := .invoke (Source.info "12:25" .void) resetName [0,1] ::
    .drop :: k) link fromOther lookup (ordinary _ _) (by omega)).trans ?_
  refine (reset (k := .drop :: k) link step r rfl (ordinary _ _) ?_).trans ?_
  · change after.blocks.size + 2 ≤ 2^31
    have len : after.blocks.size = mid.blocks.size + 2 := (release_post fromOther).size
    omega
  · rw [show resetMem after s q r = _ from combine dst src ne]
    exact Segment.one rfl rfl

end Theseus.Library.Unique
