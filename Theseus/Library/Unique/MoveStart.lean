import Theseus.Library.Unique.Constructor
import Theseus.Library.Unique.TransferStep

/-! The move initializer calls release on the existing source. Dispatch
looks past the object under construction, which is a different root. -/
namespace Theseus.Library.Unique.Fresh
open Logic Logic.Indexed

variable {p : Program} {f : Fresh} {m : Memory} {d : Site} {q : Point}
  {i : Info} {k : Code} {vs : Stack}

def moveArg (d : Site) := Method.Arg.record "d2" cls d.loc
abbrev moveFrame (f : Fresh) (m : Memory) (d : Site) :=
  Method.frame cls f.loc (moveArg d) (f.started m)

theorem staged (h : Pending f m) (src : Ready m d q) (prior : d.member < f.bs.size) :
    Ready (f.started m) d q := by
  refine src.transport h.runtime ?_
  intro j lt loc
  have before := src.layout.before
  refine Pending.stage_old _ _ _ lt ?_
  rcases loc with (rfl | rfl) | rfl
  · exact Nat.ne_of_lt (Nat.lt_trans before prior)
  · exact Nat.ne_of_lt prior
  · exact h.outside src.target

private theorem dispatch (h : Pending f m) (src : Ready m d q) (prior : d.member < f.bs.size)
    (ordinary : Object.Ordinary k) (j : Info) :
    dispatchPhase (f.moveFrame m d) (.loc d.loc)
        (.initField j none Source.data :: f.fieldTail i moveName k) = .loc d.loc := by
  have ne : f.bs.size ≠ d.root := Nat.ne_of_gt (Nat.lt_trans src.layout.before prior)
  have other : (Value.loc f.loc == .loc d.loc) = false := by
    change ((f.bs.size == d.root) && true) = false
    simp [ne]
  have a : (f.moveFrame m d).blocks[f.bs.size]? = some (some (f.building m)) :=
    (Method.prior (m := f.started m) (cls := cls) (a := f.loc) (arg := moveArg d)
      (by rw [Pending.started_size]; exact Nat.lt_succ_of_lt h.bound)).trans (h.stage_root _)
  have elem : (f.moveFrame m d).element f.loc = .ok (f.building m) := by
    simp [Memory.element,Memory.storageAt,loc,h.nz,a,building,Site.header]
  have whole : (f.moveFrame m d).mostDerived (.loc f.loc) = .ok (.loc f.loc) := by
    have r : (f.moveFrame m d).receiver (.loc f.loc) = .ok (f.loc, f.building m) := by
      simp only [Memory.receiver,Memory.recordAt,elem,Bind.bind,Except.bind,Pure.pure,Except.pure]
      rfl
    simp only [Memory.mostDerived,r,Bind.bind,Except.bind,
      show (f.building m).derivedRoot = none from rfl,Option.getD_none,elem]
    rfl
  simp only [dispatchPhase,fieldTail,returnTo,next,List.findSome?,whole,Except.toOption,
    other,Bind.bind,Option.bind]
  exact ordinary _ _

private theorem afterRelease (h : Pending f m) (src : Ready m d q)
    (prior : d.member < f.bs.size) :
    releaseMem (f.moveFrame m d) d q = f.localFrame (set m d q none) (moveArg d) 2 := by
  have lt := src.layout.bound
  have size : (set m d q none).blocks.size = m.blocks.size := by simp [set,put]
  have buildingEq : f.building (set m d q none) = f.building m := by
    simp only [building,site,size]
  have eq : set (f.started m) d q none = f.started (set m d q none) := by
    unfold started stage
    rw [buildingEq]
    simp only [set,put,Site.field,Array.setIfInBounds_comm _ _ (Nat.ne_of_lt prior)]
    simp (disch := omega) [Array.setIfInBounds,Array.set_push,h.bound,lt,Nat.lt_succ_of_lt lt]
  have inFrame : set (f.moveFrame m d) d q none =
      Method.frame cls f.loc (moveArg d) (set (f.started m) d q none) := by
    have hi : d.member < (f.started m).blocks.size := by rw [Pending.started_size]; omega
    simp (disch := omega) [set,put,moveFrame,moveArg,Method.frame,Method.Arg.attach,Site.field,
      Array.setIfInBounds,Array.set_push,hi,Nat.lt_succ_of_lt hi]
  unfold releaseMem
  rw [inFrame,eq]

theorem initializeMove (link : Header.Linked library p) (h : Pending f m) (src : Ready m d q)
    (prior : d.member < f.bs.size) (ordinary : Object.Ordinary k) (room : m.blocks.size + 4 ≤ 2^31) :
    let e := Source.releaseAt "10:47" "d2"
    To p (.live (.exec (.fieldInit Source.data e) :: f.fieldTail i moveName k) vs
      (f.moveFrame m d))
      (.live (.initField e.info none Source.data :: f.fieldTail i moveName k) (ptr q :: vs)
        (f.localFrame (set m d q none) (moveArg d) 2)) := by
  intro e
  have active : Ready (f.moveFrame m d) d q := by
    refine (staged h src prior).transport ?_ ?_
    · exact Method.runtime (m := f.started m) (cls := cls) (a := f.loc) (arg := moveArg d) h.runtime
    · intro j lt _
      exact Method.prior (m := f.started m) (cls := cls) (a := f.loc) (arg := moveArg d) lt
  have lookup : (f.moveFrame m d).lookup "d2" = .ok (.loc d.loc) := by
    simp [moveFrame,moveArg,Method.frame,Method.scope,Method.Arg.names,Memory.lookup,List.lookup]
    rfl
  rw [← afterRelease h src prior]
  refine (prepare (by intros; rfl)).trans ?_
  exact release_at link active lookup (dispatch h src prior ordinary _) (by
    simpa [moveFrame,Method.frame,Method.Arg.attach,moveArg,Pending.started_size,
      Nat.add_assoc] using room)

end Theseus.Library.Unique.Fresh
