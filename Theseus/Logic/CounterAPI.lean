import Theseus.Logic.Hoare
import Theseus.Logic.Arguments

/-! Open proof rules for a by-reference client of a class with nullary
methods. The frame can include other objects. A view supplies an abstract
predicate, not executable semantics. Each application requires a Call
proof for the actual method and the same view. -/

noncomputable section
namespace Theseus.Logic.Object
open Iris Iris.BI
local bi (IProp CppGF)

abbrev StorageMap := Array (Option Block)

/-- Each by-value synthetic receiver leaves one expired slot. -/
def holes (bs : StorageMap) : Nat → StorageMap
  | 0 => bs
  | d+1 => (holes bs d).push none

theorem holes_size (bs : StorageMap) (d : Nat) : (holes bs d).size = bs.size + d := by
  induction d <;> simp [holes, *, Nat.add_assoc]

theorem holes_at {bs : StorageMap} {j : Nat} (bound : j < bs.size) (d : Nat) :
    (holes bs d)[j]? = bs[j]? := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have ne : j ≠ bs.size + d := by omega
    simp [holes, Array.getElem?_push, holes_size, ih, ne]

/-- An abstract family of caller stores and spatial assertions. The
only facts needed for reference binding are that the address designates
a live object and that taking its address needs no array projection. -/
structure View where
  loc : Addr
  own : GName → Int → Assertion
  image : Int → StorageMap
  slots : Nat
  size : ∀ n, (image n).size = slots
  valid : ∀ n, ∃ b, (Memory.mk (image n) []).element loc = .ok b ∧
    b.phase = .live ∧ b.arraySite = none

def View.mem (c : View) (n : Int) (d : Nat) (sc : List Scope) : Memory :=
  ⟨holes (c.image n) d,sc⟩

def View.post (c : View) (γ : GName) (n : Int) (d : Nat) (sc : List Scope)
    (r : Value) : Ensures :=
  fun e out w => iprop(⌜e = .value r ∧ out = c.mem n d sc ∧ w = []⌝ ∗ c.own γ n)

/-- The restricted fragment calls methods outside an active
construction or destruction of the receiver. -/
def Ordinary (k : Code) := ∀ m v, dispatchPhase m v k = v

def Runtime (sc : List Scope) := sc.findSome? Scope.constantStart = none

def Method (p : Program) (name : String) (c : View) (n z : Int) (r : Value) :=
  ∀ γ i k vs sc d, Ordinary k → Runtime sc → c.slots + d < 2^31 →
    Call γ p i name [0] (.ptr c.loc :: vs) (c.mem n d sc) (c.own γ n) k vs
      (c.post γ z (d+1) sc r)

def RefCall (p : Program) (name : String) (c : View) (n z : Int) (cost : Nat) :=
  ∀ γ i k vs sc, Ordinary k → Runtime sc → c.slots + cost ≤ 2^31 →
    Call γ p i name [0] (.loc c.loc :: vs) (c.mem n 0 sc) (c.own γ n) k vs
      (c.post γ z cost sc (.num z))

def bindings (c : View) (id : String) (sc : List Scope) : List Scope :=
  {} :: { names := [(id,c.loc)] } :: sc

def tailCode (name : String) (ss : List Stmt) (k : Code) : Code :=
  ss.map Instr.exec ++ .leave :: .endCall name .int :: k

def Body (p : Program) (name id : String) (c : View) (ss : List Stmt)
    (n : Int) (d : Nat) (z : Int) (cost : Nat) :=
  ∀ γ k vs sc, Ordinary k → Runtime sc → c.slots + cost ≤ 2^31 →
    Triple γ p (.live (tailCode name ss k) vs (c.mem n d (bindings c id sc)))
      (c.mem n d (bindings c id sc)) (c.own γ n) k vs
      (c.post γ z cost sc (.num z))

variable {p : Program} {name id fn cls : String} {c : View} {n y z : Int}
    {d cost : Nat} {ss : List Stmt} {k : Code} {sc : List Scope} {i j h g : Info}

theorem View.element (c : View) (n : Int) (d : Nat) (sc : List Scope) :
    ∃ b, (c.mem n d sc).element c.loc = .ok b ∧ b.arraySite = none := by
  obtain ⟨b,elem,_,noArr⟩ := c.valid n
  refine ⟨b,?_,noArr⟩
  have bound : c.loc.block < (c.image n).size := by
    apply Classical.byContradiction
    intro bad
    have absent : (c.image n)[c.loc.block]? = none := Array.getElem?_eq_none (Nat.le_of_not_gt bad)
    simp [Memory.element, Memory.storageAt, absent] at elem
    split at elem <;> first | contradiction | (rename_i he; split at he <;> contradiction)
  simpa only [View.mem, Memory.element, Memory.storageAt, holes_at bound] using elem

theorem View.address (c : View) (n : Int) (d : Nat) (sc : List Scope) :
    (c.mem n d sc).address (.loc c.loc) = .ok (.ptr c.loc) := by
  obtain ⟨_,elem,none⟩ := c.element n d sc
  simp [Memory.address, elem, none, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem addressOf {e : Expr} {m : Memory} {a : Addr} {cat : Cat} {loc : String}
    (obj : Eval p e m (.loc a) m)
    (ptr : m.address (.loc a) = .ok (.ptr a)) :
    Eval p (.unary ⟨.ptr (.record cls),cat,loc⟩ "&" false e) m (.ptr a) m := by
  intro k vs
  let i := Info.mk (.ptr (.record cls)) cat loc
  refine To.step (u := .live (.eval e :: .unary i "&" false :: k) vs m) rfl rfl ?_
  refine (obj _ _).trans (Segment.one ?_ rfl)
  change [applyUnary i "&" false k (.loc a :: vs) m] = _
  simp [applyUnary, i, unaryOp, pop, checked, ptr, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem Ordinary.tail (ok : Ordinary k) (name : String) (ss : List Stmt) :
    Ordinary (tailCode name ss k) := by
  induction ss with
  | nil => exact ok
  | cons _ _ ih => exact ih

theorem arg_eval (i : Info) (c : View) (id : String) (n : Int) (d : Nat) (sc : List Scope) :
    Eval p (.var i id) (c.mem n d (bindings c id sc)) (.loc c.loc) (c.mem n d (bindings c id sc)) := by
  apply Eval.var
  simp [Memory.lookup, View.mem, bindings, List.findSome?, List.lookup]
  rfl

theorem world_transfer {m out : Memory} {γ : GName}
    (tr : ∀ j b n, HasInt m ⟨j,0⟩ b n → HasInt out ⟨j,0⟩ b n) :
    world γ m ⊢ world γ out :=
  world.transport tr

theorem use_method {e : Expr} {r : Value} {γ : GName} {vs : Stack} {P : Assertion}
    {w : Word} {Φ : Post}
    (arg : Eval p e (c.mem n d sc) (.ptr c.loc) (c.mem n d sc))
    (spec : Method p fn c n y r) (ok : Ordinary k) (runtime : Runtime sc)
    (room : c.slots + d < 2^31)
    (next : world γ (c.mem y (d+1) sc) ∗ c.own γ y ∗ P ⊢
      wp p (.live k (r :: vs) (c.mem y (d+1) sc)) w Φ) :
    world γ (c.mem n d sc) ∗ c.own γ n ∗ P ⊢
      wp p (.live (.eval (.call i fn [e]) :: k) vs (c.mem n d sc)) w Φ := by
  refine To.wp (Arguments.call1.trans (arg _ _)) ?_
  apply Triple.use (Triple.frame (spec γ i k vs sc d ok runtime room) P)
  intro exit out events
  unfold View.post
  iintro ⟨W,⟨%post,X⟩,F⟩
  obtain ⟨rfl,rfl,rfl⟩ := post
  simp only [resume, List.append_nil]
  iapply next $$ [$W $X $F]

/-- Use the result of a reference call in the live caller. The frame can
include a second receiver whose methods will be used after the call. -/
theorem invoke_ref {γ : GName} {vs : Stack} {w : Word} {Φ : Post}
    (call : RefCall p fn c n z d) (frame : Assertion)
    (ordinary : Ordinary k) (runtime : Runtime sc) (room : c.slots + d ≤ 2^31)
    (next : world γ (c.mem z d sc) ∗ c.own γ z ∗ frame ⊢
      wp p (.live k (.num z :: vs) (c.mem z d sc)) w Φ) :
    world γ (c.mem n 0 sc) ∗ c.own γ n ∗ frame ⊢
      wp p (.live (.invoke i fn [0] :: k) (.loc c.loc :: vs) (c.mem n 0 sc)) w Φ := by
  apply Triple.use (Triple.frame (call γ i k vs sc ordinary runtime room) frame)
  intro e out events
  unfold View.post
  iintro ⟨W,⟨%ok,C⟩,F⟩
  obtain ⟨rfl,rfl,rfl⟩ := ok
  simp only [resume,List.append_nil]
  iapply next $$ [$W $C $F]

/-- Addition of a stable integer expression and a method result. Both
orders must be exhaustive, and the left operand must read the same
value before and after the call. No restriction on the spatial frame. -/
theorem add_method {γ : GName} {vs : Stack} {w : Word} {Φ : Post}
    {R : Assertion} {x r : Int} {left arg : Expr}
    (spec : Method p fn c n y (.num r)) (fits : Fits (x+r))
    (ty : i.ty = .int)
    (plan : CoreLife.outgoing p
      (.live (.eval (.binary i "+" left (.call j fn [arg])) :: k) vs (c.mem n d sc)) =
      [.live (.eval left :: .eval (.call j fn [arg]) :: .binary i "+" false :: k) vs (c.mem n d sc),
       .live (.eval (.call j fn [arg]) :: .eval left :: .binary i "+" true :: k) vs (c.mem n d sc)])
    (before : Eval p left (c.mem n d sc) (.num x) (c.mem n d sc))
    (after : Eval p left (c.mem y (d+1) sc) (.num x) (c.mem y (d+1) sc))
    (receiver : Eval p arg (c.mem n d sc) (.ptr c.loc) (c.mem n d sc))
    (ok : Ordinary k) (runtime : Runtime sc) (room : c.slots + d < 2^31)
    (next : world γ (c.mem y (d+1) sc) ∗ c.own γ y ∗ R ⊢
      wp p (.live k (.num (x+r) :: vs) (c.mem y (d+1) sc)) w Φ) :
    world γ (c.mem n d sc) ∗ c.own γ n ∗ R ⊢ wp p
      (.live (.eval (.binary i "+" left (.call j fn [arg])) :: k) vs (c.mem n d sc)) w Φ := by
  let out := c.mem y (d+1) sc
  have compute : binaryOp out i.ty "+" (.num x) (.num r) = .ok (out,.num (x+r)) := by
    rw [ty]
    change (arithmetic .int (x+r)).bind (fun v => Except.ok (out,v)) = _
    rw [arithmetic_int fits]
    rfl
  apply wp_next
  intro t step
  have h := CoreLife.mem_outgoing.mpr step
  rw [plan] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> simp only [RollbackTrace.observe, List.append_nil]
  · refine To.wp (before _ _) ?_
    refine use_method receiver spec ok runtime room ?_
    refine To.wp (Segment.one ?_ rfl) next
    change [applyBinary i "+" false k (.num r :: .num x :: vs) out] = _
    simp [applyBinary, operands, compute]
    rfl
  · refine use_method receiver spec ok runtime room ?_
    refine To.wp (after _ _) ?_
    refine To.wp (Segment.one ?_ rfl) next
    change [applyBinary i "+" true k (.num x :: .num r :: vs) out] = _
    simp [applyBinary, operands, compute]
    rfl

theorem method_then {cat : Cat} {loc : String}
    {r : Value} (spec : Method p fn c n y r)
    (rest : Body p name id c ss y (d+1) z cost) (budget : d < cost) :
    Body p name id c (.eval (.call i fn [.unary ⟨.ptr (.record cls),cat,loc⟩
      "&" false (.var j id)]) :: ss) n d z cost := by
  intro γ k vs sc ok runtime room w Φ
  let K := tailCode name ss k
  let m := c.mem n d (bindings c id sc)
  have quiet : Ordinary (.drop :: K) := ok.tail name ss
  refine To.wp (Segment.one (t := .live (.eval (.call i fn [.unary ⟨.ptr (.record cls),cat,loc⟩
    "&" false (.var j id)]) :: .drop :: K) vs m) rfl rfl) ?_
  refine use_method (addressOf (arg_eval j c id n d sc) (c.address ..))
    spec quiet runtime (by omega) ?_
  exact To.wp (Segment.one rfl rfl) (rest γ k vs sc ok runtime room w Φ)

theorem return_method {cat : Cat} {loc : String}
    (spec : Method p fn c n z (.num z)) :
    Body p name id c [.ret (some (.call i fn [.unary ⟨.ptr (.record cls),cat,loc⟩
      "&" false (.cast h "NoOp" (.var j id))]))] n d z (d+1) := by
  intro γ k vs sc ok runtime room w Φ
  let K := Instr.jump .ret :: tailCode name [] k
  let m := c.mem n d (bindings c id sc)
  have quiet : Ordinary K := ok
  refine To.wp (Segment.one (t := .live (.eval (.call i fn [.unary ⟨.ptr (.record cls),cat,loc⟩
    "&" false (.cast h "NoOp" (.var j id))]) :: K) vs m) rfl rfl) ?_
  refine use_method (addressOf (Eval.cast (arg_eval j c id n d sc) (by decide) rfl)
    (c.address ..)) spec quiet runtime (by omega) ?_
  let dst := c.mem z (d+1) (bindings c id sc)
  have leave : To p (.live K (.num z :: vs) dst)
      (.live k (.num z :: vs) (c.mem z (d+1) sc)) := by
    refine To.step (u := .live (.leave :: .jump .ret :: .endCall name .int :: k)
      (.num z :: vs) dst) rfl rfl ?_
    refine (To.leave rfl).trans ?_
    refine To.step (u := .live (.leave :: k) (.num z :: vs) dst.leave) rfl rfl ?_
    exact To.leave (m := dst.leave) rfl
  apply To.wp leave
  unfold cont
  iintro ⟨W,X,H⟩
  have change : world γ dst ⊢ world γ (c.mem z (d+1) sc) :=
    world_transfer (fun _ _ _ ok => ok.transport rfl runtime)
  ihave W := change $$ W
  ispecialize H $$ %(.value (.num z)) %(c.mem z (d+1) sc) %([] : Word) W
  simp only [resume,List.append_nil]
  iapply H
  unfold View.post
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl⟩

/-- Check linkage, parameter passing and the exact translated body. -/
theorem function (novirtual : isVirtual name = false) (plain : id ≠ "this")
    (lookup : p.funcs.find? (·.name == name) =
      some ⟨name,[⟨id,.record cls,true⟩],.int,.block ss,false⟩)
    (proof : Body p name id c ss n 0 z cost) :
    RefCall p name c n z cost := by
  intro γ i k vs sc ok runtime room w Φ
  let m := c.mem n 0 sc
  let entry := c.mem n 0 ({names := [(id,c.loc)]} :: sc)
  have hm : isMethod p name = false := by simp [isMethod,novirtual,lookup,plain]
  have running : m.inConstant = false := by
    change (sc.findSome? Scope.constantStart).isSome = false
    rw [show sc.findSome? Scope.constantStart = none from runtime]
    rfl
  obtain ⟨b,el,_⟩ := c.element n 0 sc
  have element : m.enter.element c.loc = .ok b := el
  have bind : bindParam m.enter ⟨id,.record cls,true⟩ (.loc c.loc) = .ok entry := by
    simp [bindParam,Memory.bind,element,Bind.bind,Except.bind]
    rfl
  have enter : enterFunction p name [.loc c.loc] k vs m =
      .ok (.live (.exec (.block ss) :: .endCall name .int :: k) vs entry) := by
    simp [enterFunction,lookup,running,plain,List.foldlM,bind,Bind.bind,Except.bind,
      Pure.pure,Except.pure]
  refine To.wp (To.step (u := .live (.exec (.block ss) :: .endCall name .int :: k) vs entry)
      ?_ rfl (Segment.one (t := .live (tailCode name ss k) vs (c.mem n 0 (bindings c id sc))) rfl rfl))
    ?_
  rotate_left
  · have change : world γ m ⊢ world γ (c.mem n 0 (bindings c id sc)) :=
      world_transfer (fun _ _ _ ok => ok.transport rfl runtime)
    iintro ⟨W,X,H⟩
    ihave W := change $$ W
    iapply proof γ k vs sc ok runtime room w Φ $$ [$W $X $H]
  change [(if isVirtual name then ("virtualCall",invokeVirtual p i name [0] k (.loc c.loc :: vs) m)
    else ("invoke",invoke p i name [0] k (.loc c.loc :: vs) m)).2] = _
  rw [novirtual]
  have hg : gather [0] (.loc c.loc :: vs) = ([.loc c.loc],vs) := rfl
  simp [invoke,hg,hm,lookup,enter,checked]

/-- Check lookup, the reference binder and the translated block. -/
macro "cpp_object_function" : tactic =>
  `(tactic| (refine Object.function rfl ?_ rfl ?_; · decide))

/-- The source statement determines whether the method result is
discarded or returned. Only the constant slot budget is automatic. -/
macro "cpp_method " spec:term : tactic =>
  `(tactic| first
    | (apply Object.method_then $spec; case budget => try first | assumption | decide | omega)
    | exact Object.return_method $spec)

/-- Apply a framed reference call in an ordinary runtime context. -/
macro "cpp_object_call " spec:term " with " frame:term : tactic =>
  `(tactic| (apply Object.invoke_ref $spec $frame
             case ordinary => try first | assumption | (intro; intro; rfl)
             case runtime => try first | assumption | rfl
             case room => try first | assumption | decide | omega))

end Theseus.Logic.Object

namespace Theseus.Logic.Counter
open Object

def inc := "_ZN7Counter3incEv"
def read := "_ZNK7Counter4readEv"
def advance := "_Z7advanceR7Counter"

def IncSpec (p : Program) (c : View) :=
  ∀ n, Fits n → Fits (n+1) → Method p inc c n (n+1) .unit

def ReadSpec (p : Program) (c : View) :=
  ∀ n, Fits n → Method p read c n n (.num n)

def AdvanceSpec (p : Program) (c : View) :=
  ∀ n, Fits n → Fits (n+2) → RefCall p advance c n (n+2) 3

end Theseus.Logic.Counter
