import Theseus.Library.Mini.PushLength
import Theseus.Library.Mini.WrapperCall

/-! Set the next capacity and leave the local capacity block and
receiver on either exit of copy_and_grow. -/
namespace Theseus.Library.Mini.Push
open Logic Logic.Indexed

variable {p : Program} {m out : Memory} {s : Site} {q : State} {x : Item} {n : Nat}
  {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}

theorem prepare (link : Header.Linked library p) (h : Ready m s q)
    (borrow : Tracked.Members m q.plan x) (hd : gather order stack = ([.ptr s.loc,.loc x.loc],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size+2 ≤ 2^31)
    (no : ¬q.size < q.cap) (le : q.size < limit) :
    To p (.live (.invoke i pushName order :: k) stack m)
      (.live (.eval Source.pushCall :: .drop :: tail k) vs (table m s x (next q))) := by
  have path := full (i := i) link h borrow hd ordinary (by omega) no
  rw [beq_eq_false_iff_ne.mpr (show (q.size : Int) ≠ limit by omega)] at path
  refine path.trans ((Exec.skip _ _).trans ?_)
  refine (double (x := x) h le room _ _).trans ((one h _ _).trans ((clamp h _ _).trans ?_))
  exact Segment.one rfl rfl

theorem leaves (intact : Wrapper.Intact m (table m s x n) out) :
    out.actions = [] ∧ out.leave.actions = [] ∧ out.leave.leave = Wrapper.close m out := by
  let a := localSite m s x
  let old : Memory := ⟨out.blocks,(Method.frame cls s.loc (arg x) m).scopes⟩
  have argAt : out.blocks[a.blocks.size]? = some (some (a.liveInt n)) :=
    (intact.kept _ (by unfold a; rw [local_size];omega) (by unfold a; rw [local_size];omega)).trans
      (a.present _)
  have self : out.blocks[m.blocks.size]? = some (some (Method.self cls s.loc)) := by
    refine (intact.kept _ (by omega) (by omega)).trans ?_
    simp only [table,Automatic.Site.install,Array.getElem?_push,
      ite_eq_right (show m.blocks.size ≠ (localSite m s x).blocks.size by rw [local_size];omega)]
    simp [localSite,body,arg,Method.frame,Memory.enter,Method.Arg.attach]
  have plain : Dynamic.Plain (a.liveInt n) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have back : out.leave = Dynamic.released old (m.blocks.size+1) := by
    have leave : out.leave = Method.release old a.blocks.size := by
      simp only [Memory.leave,intact.scopes,table,Automatic.Site.install,localSite];rfl
    have scalar : Method.release old a.blocks.size = old.expire a.blocks.size := by
      simp [Method.release,show old.blocks[a.blocks.size]? = _ from argAt,
        Automatic.Site.liveInt,Automatic.Site.reservedInt]
    rw [leave,scalar,plain.expire (m := old) argAt,show a.blocks.size = _ from local_size]
  have first : out.leave.blocks[m.blocks.size]? = some (some (Method.self cls s.loc)) := by
    rw [back,Dynamic.released_other _ (by omega)]
    exact self
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  refine ⟨?_,?_,?_⟩
  · simp [Memory.actions,intact.scopes,table,Automatic.Site.install,localSite,empty]
  · simp [back,Dynamic.released,old,Method.frame,Method.scope,Memory.actions,empty]
  · rw [back] at first ⊢
    exact Method.release_param (m := ⟨(Dynamic.released old (m.blocks.size+1)).blocks,m.scopes⟩)
      (t := .ptr ty) (v := .ptr s.loc) first

theorem cleanup : Wrapper.Cleanup p m (table m s x n) (tail k) k vs := by
  constructor
  · intro out intact
    obtain ⟨a,b,back⟩ := leaves intact
    rw [← back]
    refine To.step (u := .live (tail k) vs out) rfl rfl ((To.leave a).trans ?_)
    exact To.step (u := .live (.leave :: k) (.unit :: vs) out.leave) rfl rfl (To.leave b)
  · intro out ex intact
    obtain ⟨a,b,back⟩ := leaves intact
    rw [← back]
    exact (Arguments.propagate (rest := .endCall pushName .void :: k) rfl a).trans
      (Arguments.propagate rfl b)

end Theseus.Library.Mini.Push
