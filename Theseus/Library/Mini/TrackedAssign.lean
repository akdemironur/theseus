import Theseus.Library.Mini.TrackedWrite

/-! Assignment invokes the selected rvalue overload and returns the
destination lvalue. No charge is made on either plan, even if the plans
differ. A self-assignment takes the no-write branch. -/
namespace Theseus.Library.Mini.Tracked.Transfer
open Logic Logic.Indexed

def result (k : Code) : Code :=
  .exec Source.returnSelf :: .leave :: .endCall trackedAssignName trackedTy :: .barrier :: k

variable {m : Memory} {x y : Item} {q r : Plan} {p : Program} {i : Info}
  {k : Code} {order : List Nat} {stack vs : Stack}

theorem inside_at (h : ItemAt m r y) :
    ItemAt (inside m x y) r y :=
  h.transport (fun _ _ lt => Method.prior lt) (Method.runtime h.plan.runtime)

theorem roots (h : ItemAt m q x) : Root m x.root trackedTy :=
  ⟨_,h.layout.direct.present,rfl,rfl,rfl,Nat.zero_lt_one⟩

theorem start (link : Header.Linked library p) (dst : ItemAt m q x)
    (src : ItemAt m r y) (hd : gather order stack = ([.ptr x.loc,.loc y.loc],vs))
    (ordinary : Object.Ordinary k) (space : m.blocks.size+1 ≤ 2^31) :
    To p (.live (.invoke i trackedAssignName order :: k) stack m)
      (.live (.choose Source.notSame.info [.exec Source.assignBody] [.exec .skip] ::
        result k) (boolean (x.root != y.root) :: vs) (inside m x y)) := by
  have d := dst.layout.direct
  have enter := Method.enter_checked (barrier := true) (i := i) (arg := arg y) (cls := trackedCls)
    (code := Source.trackedAssign.body) (result := trackedTy) rfl (Source.trackedAssign_def link)
    (ordinary _ _) dst.plan.runtime space ⟨_,src.layout.direct.element⟩ d.mostDerived
    (d.checkCall (.inl rfl)) d.recordName hd
  have left : ItemAt (inside m x y) q x :=
    dst.transport (fun _ _ lt => Method.prior lt) (Method.runtime dst.plan.runtime)
  have right := inside_at (x := x) src
  obtain ⟨_,name,load⟩ := receiver (arg := arg y) (Members.dynamic dst)
    (by change "d9" ≠ "this"; decide)
  have look : (inside m x y).lookup "d9" = .ok (.loc y.loc) := rfl
  have guard : Eval p Source.notSame (inside m x y) (boolean (x.root != y.root)) (inside m x y) :=
    (roots left).eval_ne (roots right) rfl (fun _ _ => rfl)
      (Eval.cast (Eval.var name) (by decide) load)
      (Object.addressOf (Eval.var look) right.layout.direct.address)
  refine enter.trans (Arguments.seq.trans (Arguments.block.trans ?_))
  refine To.step (u := .live (.eval Source.notSame :: .choose Source.notSame.info
    [.exec Source.assignBody] [.exec .skip] :: result k) vs (inside m x y)) rfl rfl ?_
  exact guard _ _

theorem finish (dst : ItemAt m q x) :
    To p (.live (result k) vs (inside m x y))
      (.live k (.loc x.loc :: vs) (Method.padded m 1)) := by
  let cur := inside m x y
  have h : Method.Returning m cur trackedCls x.loc (arg y) :=
    ⟨rfl,rfl,by simp [cur,arg,Method.frame,Memory.enter,Method.Arg.attach]⟩
  have back : Method.restored m cur = Method.padded m 1 := by
    simp [Method.restored,cur,Method.frame,Method.Arg.attach,arg,Memory.enter,
      Array.setIfInBounds,Array.set_push,Method.padded,Object.holes]
  obtain ⟨_,name,load⟩ := receiver (arg := arg y) (Members.dynamic dst)
    (by change "d9" ≠ "this"; decide)
  have ref : Eval p (Source.deref "37:12" trackedTy (Source.readVar "37:13" "this" ptrTy))
      cur (.loc x.loc) cur :=
    Eval.dereference (Eval.cast (Eval.var name) (by decide) load)
      (dst.layout.direct.inside (arg := arg y)).designate
  rw [← back]
  exact h.returnValue ref

theorem self (link : Header.Linked library p) (dst : ItemAt m q x)
    (hd : gather order stack = ([.ptr x.loc,.loc x.loc],vs))
    (ordinary : Object.Ordinary k) (space : m.blocks.size+1 ≤ 2^31) :
    To p (.live (.invoke i trackedAssignName order :: k) stack m)
      (.live k (.loc x.loc :: vs) (Method.padded m 1)) := by
  have enter := start (i := i) link dst dst hd ordinary space
  rw [bne_self_eq_false] at enter
  exact enter.trans ((To.choose (b := false) rfl).trans
    ((Exec.skip _ _).trans (finish (y := x) dst)))

theorem post (dst : ItemAt m q x) (src : ItemAt m r y)
    (apart : ∀ j, x.owns j → ¬y.owns j) :
    ItemAt (transfer m x y) q (changed x y.value) ∧ ItemAt (transfer m x y) r (changed y 0) ∧
    Changes m (transfer m x y) 0 (writes x y) := by
  have pending := moved_from src apart
  exact ⟨other (update dst _) _ (fun hit => apart _ hit (by simp [Item.owns,Item.payload])),
    update pending _,((effect dst _).widen (V := writes x y) (fun _ => Or.inl)).trans
      ((effect pending _).widen (fun _ => Or.inr))⟩

theorem assign (link : Header.Linked library p) (dst : ItemAt m q x) (src : ItemAt m r y)
    (apart : ∀ j, x.owns j → ¬y.owns j)
    (hd : gather order stack = ([.ptr x.loc,.loc y.loc],vs))
    (ordinary : Object.Ordinary k) (space : m.blocks.size+1 ≤ 2^31) :
    ∃ out, To p (.live (.invoke i trackedAssignName order :: k) stack m)
        (.live k (.loc x.loc :: vs) out) ∧ Changes m out 1 (writes x y) ∧
      ItemAt out q (changed x y.value) ∧ ItemAt out r (changed y 0) := by
  have ne : x.root ≠ y.root := by
    intro eq
    exact apart _ (show x.owns x.root by simp [Item.owns]) (by simp [Item.owns,eq])
  have enter := start (i := i) link dst src hd ordinary space
  rw [bne_iff_ne.mpr ne] at enter
  obtain ⟨d,s,e⟩ := post dst src apart
  refine ⟨Method.padded (transfer m x y) 1,?_,e.trans (Changes.holes _ 1 _),
    d.transport (fun _ _ lt => Object.holes_at lt 1) d.plan.runtime,
    s.transport (fun _ _ lt => Object.holes_at lt 1) s.plan.runtime⟩
  refine enter.trans ((To.choose (b := true) rfl).trans ?_)
  refine (branch dst src apart _ _).trans ?_
  exact finish (x := changed x y.value) (y := y) d

end Theseus.Library.Mini.Tracked.Transfer
