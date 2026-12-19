import Theseus.Logic.CounterConstruction

/-! The initializer evaluates the constructor parameter and starts the
integer member lifetime. Both ephemeral parameters are retired before
ownership of the complete object is issued to the caller. -/
noncomputable section
namespace Theseus.Logic.Counter
open Object Iris Iris.BI
local bi (IProp CppGF)
set_option maxHeartbeats 1500000

namespace Fresh
variable (f : Fresh) (n : Int)

abbrev during := f.inside n f.uninit
abbrev initialized := f.inside n (member f.bs.size 0 n)
abbrev pending := Memory.mk (f.allocated n f.building) (f.named :: f.rest)

theorem owner_el : (f.during n).element f.root = .ok f.building := by
  have pres : (f.during n).blocks[f.root.block]? = some (some f.building) := by
    simp only [during,inside,root,addr,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  simp only [Memory.element,Memory.storageAt,pres,show f.root.block ≠ 0 from f.nz,↓reduceIte]
  rfl

theorem field_el : (f.during n).element f.field = .ok f.uninit := by
  have pres : (f.during n).blocks[f.field.block]? = some (some f.uninit) := by
    simp only [during,inside,field,addr,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  simp only [Memory.element,Memory.storageAt,pres,show f.field.block ≠ 0 from Nat.succ_ne_zero _,↓reduceIte]
  rfl

theorem receiver_ok : fieldOwner (f.during n) none = .ok (.loc f.root) := by
  have pres : (f.during n).blocks[f.self.block]? = some (some f.receiver) := by
    simp only [during,inside,self,addr,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have load : (f.during n).load (.loc f.self) = .ok (.ptr f.root) := by
    simp only [Memory.load,Memory.element,Memory.storageAt,pres,
      show f.self.block ≠ 0 from Nat.succ_ne_zero _,↓reduceIte]
    rfl
  change ((f.during n).load (.loc f.self)).bind (f.during n).deref = _
  simp only [load,Memory.deref,f.owner_el,Bind.bind,Except.bind]
  rfl

theorem write_value :
    (f.during n).initField (.loc f.root) ⟨"d1",.int,false⟩ (.num n) = .ok (f.initialized n) := by
  have select : (f.during n).member (.loc f.root) "d1" = .ok (.loc f.field) := by
    simp only [Memory.member,Memory.recordAt,f.owner_el,Bind.bind,Except.bind]
    rfl
  have init : (f.during n).initScalar f.field (.num n) = .ok (f.initialized n) := by
    simp only [Memory.initScalar, f.field_el, Bind.bind,Except.bind,Pure.pure,Except.pure]
    have ok : f.field.index = 0 ∧ f.uninit.size = 1 ∧ f.uninit.phase = .reserved ∧
        f.uninit.scalarPrefix = none := ⟨rfl,rfl,rfl,rfl⟩
    rw [ite_eq_left ok]
    simp [during,inside,initialized,Array.setIfInBounds,Array.set_push,field,addr,Nat.add_assoc]
    rfl
  simp only [Memory.initField, select, init, Bind.bind,Except.bind]
  rfl

theorem init_body :
    Exec counter counter.funcs[0]!.body (f.during n) (f.initialized n) := by
  let argExpr := match counter.funcs[0]!.body with
    | .seq [.fieldInit _ e,_] => e
    | _ => default
  have argHas : HasInt (f.during n) f.param (arg n) n := by
    refine ⟨Nat.succ_ne_zero _,rfl,?_,rfl,rfl,rfl,rfl,rfl,f.runtime⟩
    simp only [during,inside,param,addr,Array.getElem?_push,Array.size_push]
    rfl
  have get : Eval counter argExpr (f.during n) (.num n) (f.during n) :=
    Eval.load (Eval.var rfl) argHas
  have field : Exec counter (.fieldInit ⟨"d1",.int,false⟩ argExpr) (f.during n) (f.initialized n) :=
    Exec.intField get (fun _ _ => rfl) (f.receiver_ok n) (f.write_value n)
  refine Exec.seq field ?_
  intro k vs
  exact To.step (u := .live (.leave :: k) vs (f.initialized n).enter) rfl rfl (To.leave rfl)

theorem expire_parameters : (f.initialized n).leave = f.pending n := by
  have param_ok : (f.initialized n).blocks[f.param.block]? = some (some (arg n)) := by
    simp only [initialized,inside,param,addr,Array.getElem?_push,Array.size_push]
    rfl
  let mid := Memory.mk
    ((((f.bs.push (some f.building)).push (some (member f.bs.size 0 n))).push
      (some f.receiver)).push none) (f.named :: f.rest)
  have leave_param : (Memory.mk (f.initialized n).blocks (f.named :: f.rest)).expire f.param.block = mid := by
    simp only [Memory.expire, show (f.initialized n).blocks.size = f.bs.size + 4 by
      simp [initialized,inside,Nat.add_assoc],Memory.retire,param_ok]
    change Memory.mk ((f.initialized n).blocks.setIfInBounds f.param.block none) _ = _
    simp [mid,initialized,inside,param,addr,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  have self_ok : mid.blocks[f.self.block]? = some (some f.receiver) := by
    simp only [mid,self,addr,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have leave_self : mid.expire f.self.block = f.pending n := by
    simp only [Memory.expire, show mid.blocks.size = f.bs.size + 4 by
      simp [mid,Nat.add_assoc],Memory.retire,self_ok]
    change Memory.mk (mid.blocks.setIfInBounds f.self.block none) _ = _
    simp [mid,pending,allocated,self,addr,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  change (Memory.mk (f.initialized n).blocks (f.frame :: f.named :: f.rest)).leave = _
  simp only [Memory.leave,frame,List.foldl_cons,List.foldl_nil,param_ok]
  change (match ((Memory.mk (f.initialized n).blocks (f.named :: f.rest)).expire f.param.block).blocks[f.self.block]? with
    | some (some { storage := .member, .. }) =>
      (Memory.mk (f.initialized n).blocks (f.named :: f.rest)).expire f.param.block
    | _ => ((Memory.mk (f.initialized n).blocks (f.named :: f.rest)).expire f.param.block).expire f.self.block) = _
  rw [leave_param,self_ok]
  exact leave_self

theorem publish : (f.pending n).onExit "" (.loc f.root) = f.after n := by
  have header_ok : (f.pending n).blocks[f.root.block]? = some (some f.building) := by
    simp only [allocated,root,addr,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  simp only [Memory.onExit,Memory.markLive,header_ok]
  change Memory.mk ((f.pending n).blocks.setIfInBounds f.bs.size (some f.header)) (f.scheduled :: f.rest) = _
  simp [allocated,after,Array.setIfInBounds,Array.set_push,Nat.add_assoc]


theorem construct {i : Info} {e : Expr} (type : i.ty = ty)
    (value : Eval counter e f.destination (.num n) f.destination) :
    Exec counter (f.stmt i e) f.before (f.after n) := by
  intro k vs
  let K := Instr.initLocal i f.binding f.root :: k
  refine To.step (u := .live (.exec (.decl f.binding (.construct i ctor [e])) :: k)
    vs f.before) rfl rfl ?_
  refine To.step (u := .live (.eval (.construct i ctor [e]) :: K) vs f.destination) ?_ rfl ?_
  · change [startLocal f.binding (.construct i ctor [e]) k vs f.before] = _
    unfold startLocal
    rw [f.allocate_root]
    rfl
  refine (To.constructOne value (f.launch n i type k vs)).trans ?_
  refine (f.init_body n (f.suffixK i k) vs).trans ?_
  refine To.step (u := .live (.leave :: .drop :: f.next i k) (.unit :: vs) (f.initialized n))
    rfl rfl ?_
  refine (To.leave ?_).trans ?_
  · have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [Memory.actions,initialized,inside,frame,empty]
  rw [f.expire_parameters]
  refine To.step (u := .live (f.next i k) vs (f.pending n)) rfl rfl ?_
  refine (To.register "" (.loc f.root)).trans ?_
  rw [f.publish]
  refine Segment.one ?_ rfl
  have present : (f.after n).blocks[f.root.block]? = some (some f.header) := by
    simp only [after,allocated,root,addr,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have phase : (f.after n).phaseAt f.root.block = some .live := by
    simp [Memory.phaseAt,show f.root.block ≠ 0 from f.nz,present]
    rfl
  change [finishLocal i f.binding f.root k (.loc f.root :: vs) (f.after n)] = _
  have eq : (Value.loc f.root == Value.loc f.root) = true := by
    change (f.root == f.root) = true
    change ((f.bs.size == f.bs.size) && true) = true
    simp
  simp only [finishLocal,pop,checked,phase,eq,binding,ty,Bind.bind,Except.bind]
  rfl

theorem establish (γ : GName) :
    world γ f.before ⊢ |==> (world γ (f.after n) ∗ CounterRep γ f.site n) := by
  have live : HasInt (f.after n) f.field (member f.bs.size 0 n) n := by
    refine ⟨Nat.succ_ne_zero _,rfl,?_,rfl,rfl,rfl,rfl,rfl,f.runtime⟩
    simp only [after,allocated,field,addr,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have fresh : f.before.blocks[f.field.block]? = none := by simp [before,field,addr]
  have rest : Preserves f.before (f.after n) f.field := by
    intro j b y _ h
    have lt : j < f.bs.size := h.bound
    refine h.transport ?_ f.runtime
    simp only [after,allocated,before,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  unfold CounterRep
  iintro W
  imod fresh_point live fresh rest $$ W with ⟨W,X⟩
  imodintro
  have tok : point γ f.field (member f.bs.size 0 n).generation n ⊢
      point γ (addr f.site.value) f.site.gen n := .rfl
  ihave X := tok $$ X
  iframe
  ipureintro
  simp only [Site.Header,site,allocated,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

end Fresh

theorem ctor_spec : CtorSpec := by
  intro γ f n i e _ type value
  refine Exec.triple (f.construct n type value) ?_
  iintro ⟨W,-⟩
  imod f.establish n γ $$ W with ⟨W,X⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl⟩

end Theseus.Logic.Counter
