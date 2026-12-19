import Theseus.Library.Mini.GrowAttempt
import Theseus.Logic.PointerTest

/-! The optional final append dereferences the argument only when it
is non-null. The old vector has not yet been assigned, so the source
can be one of its elements. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

def commitCode (k : Code) : Code :=
  .exec Source.growSelf :: .exec Source.growAssign :: .leave :: .endCall growName .void :: k

def lastCode (k : Code) : Code := .drop :: .leave :: commitCode k

def lastInvoke (m : Memory) (t : Site) (x : Item) (k : Code) (vs : Stack) : Theseus.State :=
  .live (.invoke (Source.info "72:26" .void) appendName [0,1] :: lastCode k)
    (.loc x.loc :: .ptr t.loc :: vs) m.enter

variable {p : Program} {m mid : Memory} {s : Site} {q v : State} {n j : Nat} {last : Addr}
  {b : Budget} {k : Code} {vs : Stack} {x : Item}

theorem Frontier.pointer (a : Frontier (temp m s q n last) mid v 0) (h : Ready m s q)
    (rt : mid.constantFloor = none) :
    Slot mid ⟨m.blocks.size+2,0⟩ (Method.param ptrTy (.ptr last)) 0 ptrTy .live (.ptr last) :=
  (Grow.pointer (s := s) h.runtime).transport (a.older (j := m.blocks.size+2) h (by omega) (by omega)) rt

theorem Frontier.pointer_name (a : Frontier (temp m s q n last) mid v 0) :
    mid.lookup "d18" = .ok (.loc ⟨m.blocks.size+2,0⟩) := by
  simp only [Memory.lookup,a.scopes]
  rfl

theorem Frontier.test (a : Frontier (temp m s q n ⟨j,0⟩) mid v 0) (h : Ready m s q)
    (guarded : m.blocks[0]? = some none) (rt : mid.constantFloor = none) :
    To p (.live (tail k) vs mid)
      (.live (.choose Source.lastTest.info [.exec (.block [.eval Source.lastCall])] [.exec .skip] ::
        commitCode k) (boolean (j != 0) :: vs) mid) := by
  have reserved : mid.blocks[0]? = some none :=
    (a.original (Array.getElem?_eq_some_iff.mp guarded).choose
      (fun hit => (h.occupied (.inr hit)).live guarded)).trans guarded
  have left : Eval p (Source.readVar "72:9" "d18" ptrTy) mid (.ptr ⟨j,0⟩) mid :=
    eval_read (Eval.var a.pointer_name) (a.pointer h rt) (by intro bad; cases bad)
  have right : Eval p (Source.null "72:17" ptrTy) mid (.ptr .null) mid :=
    Eval.cast Eval.lit (by decide) rfl
  have guard : Eval p Source.lastTest mid (boolean (j != 0)) mid :=
    Eval.null_ne reserved rfl (fun _ _ => rfl) left right
  refine To.step (u := .live (.eval Source.lastTest :: .choose Source.lastTest.info
    [.exec (.block [.eval Source.lastCall])] [.exec .skip] :: commitCode k) vs mid) rfl rfl ?_
  exact guard _ _

theorem Frontier.skip (a : Frontier (temp m s q n .null) mid v 0) (h : Ready m s q)
    (guarded : m.blocks[0]? = some none) (rt : mid.constantFloor = none) :
    To p (.live (tail k) vs mid) (.live (commitCode k) vs mid) :=
  (a.test h guarded rt).trans ((To.choose (b := false) rfl).trans (Exec.skip _ _))

theorem Frontier.entry (a : Frontier (temp m s q n x.loc) mid v 0) (h : Ready m s q)
    (input : Append.Input Tracked.Members m s q x) (rt : mid.constantFloor = none) :
    Tracked.Members mid.enter v.plan x ∧ Fits x.value ∧ ∀ j, x.owns j → ¬v.plan.owns j := by
  obtain ⟨source,fits,apart⟩ := Append.read_source h input
  rw [show v.plan = q.plan from a.shared]
  exact ⟨source.transport (fun j hit lt => a.original lt (apart j hit)) rt,fits,apart⟩

theorem Frontier.call {stop : Theseus.State}
    (a : Frontier (temp m s q n x.loc) mid v 0) (h : Ready m s q)
    (f : Copy.Frame mid s q (temp m s q n x.loc).f.site v (idx (temp m s q n x.loc)) b)
    (guarded : m.blocks[0]? = some none) (source : Tracked.Members mid.enter v.plan x)
    (ne : lastInvoke mid (temp m s q n x.loc).f.site x k vs ≠ stop)
    (run : To p (lastInvoke mid (temp m s q n x.loc).f.site x k vs) stop) :
    To p (.live (tail k) vs mid) stop := by
  obtain ⟨_,direct,_⟩ := source.root
  have nz : x.root ≠ 0 := direct.nz
  have test := a.test (p := p) (k := k) (vs := vs) h guarded f.original.runtime
  rw [bne_iff_ne.mpr nz] at test
  have left : Eval p (Source.tempAddress "72:26") mid.enter
      (.ptr (temp m s q n x.loc).f.site.loc) mid.enter :=
    Object.addressOf (Eval.var (by exact f.lookup)) f.tmp.enter.layout.vector.direct.address
  have pointer' := (a.pointer h f.original.runtime).transport (out := mid.enter) rfl f.original.runtime
  have right : Eval p (Source.deref "72:37" trackedTy (Source.readVar "72:38" "d18" ptrTy))
      mid.enter (.loc x.loc) mid.enter :=
    Eval.dereference (eval_read (Eval.var (by exact a.pointer_name)) pointer'
      (by intro bad; cases bad)) direct.designate
  refine test.trans ((To.choose (b := true) rfl).trans (Arguments.block.trans ?_))
  refine To.step (u := .live (.eval Source.lastCall :: lastCode k) vs mid.enter) rfl rfl ?_
  exact Segment.call2 run ne left right

end Theseus.Library.Mini.Grow
