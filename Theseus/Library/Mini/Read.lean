import Theseus.Library.Mini.Contract

/-! Client rules for read-only expressions. Neither the library body
nor the private representation is imported. In particular, the field
read after at() is checked in the resumed store. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {v : View} {s : Site} {q : State} {i n f c : Info} {a : Nat} {x : Item}
  {p : Program} {γ : GName} {m : Memory} {k : Code} {vs : Stack}
  {self index : Expr} {value : Value} {w : Word} {Φ : Post} {R : Assertion}

def Read (γ : GName) (p : Program) (v : View) (s : Site) (q : State) (m : Memory)
    (e : Expr) (value : Value) (cost : Nat) (k : Code) (vs : Stack) : Prop :=
  Rule γ p (.live (.eval e :: k) vs m) m (v.own γ s q) k vs
    (fun exit out events => iprop(⌜exit = .value value ∧ events = [] ∧
      v.live s q out ∧ Changes m out cost (fun _ => False)⌝ ∗ v.own γ s q))

theorem Read.use {e : Expr} {cost : Nat} (h : Read γ p v s q m e value cost k vs)
    (next : ∀ out, v.live s q out → Changes m out cost (fun _ => False) →
      heap γ out ∗ v.own γ s q ∗ R ⊢ wp p (.live k (value :: vs) out) w Φ) :
    heap γ m ∗ v.own γ s q ∗ R ⊢ wp p (.live (.eval e :: k) vs m) w Φ := by
  apply h w Φ
  intro exit out events
  iintro ⟨H,⟨%ok,V⟩,F⟩
  obtain ⟨rfl,rfl,live,step⟩ := ok
  simp only [resume,List.append_nil]
  iapply next out live step $$ [$H $V $F]

theorem View.receiver {e : Expr} {cat : Cat} {loc : String}
    (live : v.live s q m) (base : Eval p e m (.loc s.loc) m) :
    Eval p (.unary ⟨.ptr ty,cat,loc⟩ "&" false (.cast c "NoOp" e)) m (.ptr s.loc) m :=
  Object.addressOf (Eval.cast base (by decide) rfl) (v.address live)

private theorem Read.finish {e : Expr} {cost : Nat}
    (h : Apply γ p e m k vs (v.atState s q) () () value cost (fun _ => False)
      (fun _ => iprop(emp)) (fun _ => iprop(emp))) :
    Read γ p v s q m e value cost k vs := by
  intro hist post frame next
  iintro ⟨H,V,F⟩
  iapply h hist post frame (fun exit out events => by
    unfold Indexed.View.result
    simp only [View.atState]
    iintro ⟨H,⟨%ok,V,-⟩,F⟩
    iapply next exit out events
    dsimp only
    iframe
    ipureintro
    exact ok)
  simp only [View.atState]
  iframe

variable (spec : Observers p v) (live : v.live s q m) (receiver : Eval p self m (.ptr s.loc) m)
  (ordinary : Object.Ordinary k)
include spec live receiver ordinary

theorem Observers.readSize (room : m.blocks.size + 1 ≤ 2^31) :
    Read γ p v s q m (.call i sizeName [self]) (.num q.size) 1 k vs :=
  Read.finish ((spec.size _).nullary receiver ordinary live room)

theorem Observers.readCapacity (room : m.blocks.size + 1 ≤ 2^31) :
    Read γ p v s q m (.call i capacityName [self]) (.num q.cap) 1 k vs :=
  Read.finish ((spec.capacity _).nullary receiver ordinary live room)

variable (borrow : q.Borrow a x) (idx : Eval p index m (.num a) m) (room : m.blocks.size + 2 ≤ 2^31)
include borrow idx room

theorem Observers.readAt :
    Read γ p v s q m (.call i atName [self,index]) (.loc x.loc) 2 k vs :=
  Read.finish ((spec.access borrow _).unary receiver idx ordinary live room)

omit ordinary in
private theorem Observers.follow {e : Expr} {tail : Code}
    (start : To p (.live (.eval e :: k) vs m) (.live (.eval (.call i atName [self,index]) :: tail) vs m))
    (ok : Object.Ordinary tail)
    (consume : ∀ out, Projection out x →
      To p (.live tail (.loc x.loc :: vs) out) (.live k (value :: vs) out)) :
    Read γ p v s q m e value 2 k vs := by
  intro hist post frame next
  apply start.wp
  apply (Observers.readAt spec live receiver ok
    borrow idx room).use
  intro out after change
  iintro ⟨H,V,F⟩
  ihave %project := v.inspect after borrow $$ [$H $V]
  have finish := consume out project
  have cont := next (.value value) out []
  simp only [resume,List.append_nil] at cont
  iapply (finish.wp cont)
  iframe
  ipureintro
  exact ⟨trivial,trivial,after,change⟩

theorem Observers.readAddress {loc : String} :
    Read γ p v s q m (.unary ⟨.ptr trackedTy,.prvalue,loc⟩ "&" false
      (.call i atName [self,index])) (.ptr x.loc) 2 k vs := by
  let j := Info.mk (.ptr trackedTy) .prvalue loc
  refine Observers.follow (i := i) (tail := .unary j "&" false :: k)
    spec live receiver borrow idx room (Segment.one rfl rfl) ordinary ?_
  intro out project
  refine Segment.one ?_ rfl
  change [applyUnary j "&" false k (.loc x.loc :: vs) out] = _
  simp [applyUnary,j,trackedTy,unaryOp,pop,checked,project.address,Bind.bind,Except.bind,
    Pure.pure,Except.pure]

theorem Observers.readValue :
    Read γ p v s q m
      (.cast n "LValueToRValue" (.member f (.call i atName [self,index]) valueId))
      (.num x.value) 2 k vs := by
  let call := Expr.call i atName [self,index]
  let tail := Instr.field f valueId :: .cast n "LValueToRValue" :: k
  have start : To p (.live (.eval (.cast n "LValueToRValue" (.member f call valueId)) :: k) vs m)
      (.live (.eval call :: tail) vs m) :=
    To.step (u := .live (.eval (.member f call valueId) :: .cast n "LValueToRValue" :: k) vs m)
      rfl rfl (Segment.one rfl rfl)
  refine Observers.follow spec live receiver borrow idx room start ordinary ?_
  intro out project
  obtain ⟨d,field,load⟩ := project.member
  refine To.step (u := .live (.cast n "LValueToRValue" :: k) (.loc d :: vs) out) ?_ rfl ?_
  · change [readField f valueId _ _ out] = _
    simp [readField,pop,checked,field,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · refine Segment.one ?_ rfl
    change [applyCast n "LValueToRValue" k (.loc d :: vs) out] = _
    simp [applyCast,pop,checked,castValue,load,Bind.bind,Except.bind,Pure.pure,Except.pure]

end Theseus.Library.Mini
