import Theseus.Library.IntLocal
import Theseus.Library.Mini.PushEntry
import Theseus.Library.Mini.Wrapper
import Theseus.Library.Mini.WrapperCall

/-! Check the arithmetic of the local capacity declaration and both
updates, including doubling near the upper bound before the clamp. -/
namespace Theseus.Library.Mini.Push
open Logic Logic.Indexed

def localSite (m : Memory) (s : Site) (x : Item) : Automatic.Site :=
  ⟨"d27",(body m s x).blocks,{},(Method.frame cls s.loc (arg x) m).scopes⟩
def table (m : Memory) (s : Site) (x : Item) (n : Nat) :=
  let a := localSite m s x
  a.install (a.liveInt n)

variable {p : Program} {m out : Memory} {s : Site} {q : State} {x : Item} {n : Nat} {b : Block}
  {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}

theorem local_size : (localSite m s x).blocks.size = m.blocks.size+1 := size (x := x)
theorem nonzero : (localSite m s x).blocks.size ≠ 0 := by rw [local_size];omega
theorem frame (h : Ready m s q) :
    Wrapper.Frame m ((localSite m s x).install b) := by
  have length := local_size (m := m) (s := s) (x := x)
  refine ⟨by simp only [Automatic.Site.install,Array.size_push,length],?_,
    Method.runtime (a := s.loc) (cls := cls) (arg := arg x) h.runtime⟩
  intro j lt
  have low : j < (localSite m s x).blocks.size := by omega
  simp only [Automatic.Site.install,Array.getElem?_push,ite_eq_right (Nat.ne_of_lt low)]
  exact Method.prior (arg := arg x) lt

theorem view (h : Ready m s q) :
    Inside ((localSite m s x).install b) s q := by
  have f := frame (x := x) (b := b) h
  have current := h.extend f.prior f.runtime
  have lt := (Array.getElem?_eq_some_iff.mp h.layout.vector.direct.present).choose
  have small := local_size (m := m) (s := s) (x := x)
  have ctx : Context ((localSite m s x).install b) s q := by
    refine ⟨m.blocks.size,rfl,by omega,h.outside,?_⟩
    simp only [Automatic.Site.install,Array.getElem?_push,
      ite_eq_right (show m.blocks.size ≠ (localSite m s x).blocks.size by omega)]
    simp [localSite,body,arg,Method.frame,Memory.enter,Method.Arg.attach]
  exact ctx.inside current.vector

theorem double (h : Ready m s q) (le : q.size < limit) (room : m.blocks.size+2 ≤ 2^31) :
    Exec p Source.pushNext (body m s x) (table m s x (2*q.size)) := by
  let a := localSite m s x
  have verySmall : a.blocks.size < 2^31 := by rw [show a.blocks.size = _ from local_size];omega
  have read := (view (x := x) (b := a.reservedInt) h).loadCount (p := p) "115:20"
  have value : Eval p Source.pushDouble (a.install a.reservedInt) (.num (2*q.size : Nat))
      (a.install a.reservedInt) := by
    refine Eval.binary (x := 2) (y := q.size) Eval.lit read rfl rfl rfl ?_
    change (arithmetic .int (2*(q.size : Int))).bind (fun v => Except.ok (_,v)) = _
    rw [arithmetic_int (grow_fits le).1]
    simp [Except.bind]
  exact Automatic.Site.initInt (s := a) nonzero verySmall value (by intro i e bad; cases bad)

theorem one (h : Ready m s q) : Exec p Source.pushOne (table m s x n)
    (table m s x (if n = 0 then 1 else n)) := by
  let a := localSite m s x
  have rt : a.before.constantFloor = none := h.body (arg := arg x) |>.runtime
  have test : Eval p (Source.countTest "116:9" "==" "d27" (.lit (Source.info "116:17") 0))
      (table m s x n) (boolean ((n : Int) == 0)) (table m s x n) :=
    Eval.binary (x := n) (y := 0) (Automatic.Site.readInt (s := a) nonzero rt)
      Eval.lit rfl rfl rfl rfl
  split
  · next zero =>
    simp only [zero,Int.ofNat_zero,beq_self_eq_true] at test
    subst n
    intro k vs
    exact (select test).trans (Automatic.Site.writeInt (s := a) nonzero rt Eval.lit _ _)
  · next nz =>
    rw [beq_eq_false_iff_ne.mpr (show (n : Int) ≠ 0 by omega)] at test
    exact no_branch test

theorem clamp (h : Ready m s q) : Exec p Source.pushClamp (table m s x n)
    (table m s x (min limit n)) := by
  let a := localSite m s x
  have rt : a.before.constantFloor = none := (h.body (arg := arg x)).runtime
  have test : Eval p (Source.countTest "117:9" ">" "d27" (.lit (Source.info "117:16") limit))
      (table m s x n) (boolean ((n : Int) > limit)) (table m s x n) :=
    Eval.binary (x := n) (y := limit) (Automatic.Site.readInt (s := a) nonzero rt)
      Eval.lit rfl rfl rfl rfl
  by_cases le : n ≤ limit
  · rw [decide_eq_false (show ¬(n : Int) > limit by omega)] at test
    rw [Nat.min_eq_right le]
    exact no_branch test
  · rw [decide_eq_true (show (n : Int) > limit by omega)] at test
    rw [Nat.min_eq_left (show limit ≤ n by omega)]
    intro k vs
    exact (select test).trans (Automatic.Site.writeInt (s := a) nonzero rt Eval.lit _ _)

/-! Set the next capacity and leave the local capacity block and
receiver on either exit of copy_and_grow. -/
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
  refine ⟨?_,?_,?_⟩
  · simp [Memory.actions,intact.scopes,table,Automatic.Site.install,localSite,Memory.noExits]
  · simp [back,Dynamic.released,old,Method.frame,Method.scope,Memory.actions,Memory.noExits]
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
