import Theseus.Logic.CounterModel
import Theseus.Logic.PreInc
import Theseus.Logic.GuardLocal

/-! Symbolic method proofs. A receiver is an ordinary by-value pointer
parameter. It is allocated on entry and its storage expires on exit. -/

noncomputable section
namespace Theseus.Logic.Object

def thisBlock (cls : String) (a : Addr) : Block :=
  { storage := .auto, ty := some (.ptr (.record cls)), size := 1, fill := .uninit
    cells := (∅ : Std.TreeMap Nat Value).insert 0 (.ptr a) }

def frame (cls : String) (a : Addr) (m : Memory) : Memory :=
  ⟨m.blocks.push (some (thisBlock cls a)),
    {names := [("this",⟨m.blocks.size,0⟩)], owned := [m.blocks.size]} :: m.scopes⟩

variable {p : Program} {cls fn : String} {a : Addr} {m : Memory} {k : Code}
    {i : Info} {vs : Stack} {body : Stmt} {result : Ty}

theorem enter_method (plain : isVirtual fn = false)
    (defn : p.funcs.find? (·.name == fn) =
      some ⟨fn,[⟨"this",.ptr (.record cls),false⟩],result,body,false⟩)
    (phase : Ordinary k) (runtime : m.inConstant = false)
    (room : m.blocks.size < 2^31) (root : m.mostDerived (.ptr a) = .ok (.loc a))
    (check : m.checkCall (.loc a) = .ok ()) (className : m.recordName (.ptr a) = .ok cls) :
    To p (.live (.invoke i fn [0] :: k) (.ptr a :: vs) m)
      (.live (.exec body :: .endCall fn result :: k) vs (frame cls a m)) := by
  have method : isMethod p fn = true := by simp [isMethod,defn]
  have hg : gather [0] (.ptr a :: vs) = ([.ptr a],vs) := rfl
  have bind : bindParam m.enter ⟨"this",.ptr (.record cls),false⟩ (.ptr a) =
      .ok (frame cls a m) := by
    have limit : ¬ m.enter.blocks.size ≥ 2^31 := Nat.not_le.mpr room
    simp [bindParam, Memory.bind, Memory.reserve,limit,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  have enter : enterFunction p fn [.ptr a] k vs m =
      .ok (.live (.exec body :: .endCall fn result :: k) vs (frame cls a m)) := by
    simp [enterFunction,defn,runtime,className,List.foldlM,bind,Bind.bind,Except.bind,
      Pure.pure,Except.pure]
  refine Segment.one ?_ rfl
  change [(if isVirtual fn then ("virtualCall",invokeVirtual p i fn [0] k (.ptr a :: vs) m)
    else ("invoke",invoke p i fn [0] k (.ptr a :: vs) m)).2] = _
  simp [plain,invoke,hg,method,enter,checked,pop,root,phase m (.loc a),check,
    Bind.bind,Except.bind]

theorem receiver_leave :
    To p (.live (.leave :: k) vs (frame cls a m))
      (.live k vs ⟨m.blocks.push none,m.scopes⟩) := by
  have pos : (m.blocks.push (some (thisBlock cls a)))[m.blocks.size]? =
      some (some (thisBlock cls a)) := by simp
  have expire : (frame cls a m).leave = ⟨m.blocks.push none,m.scopes⟩ := by
    simp only [Memory.leave,frame,List.foldl_cons,List.foldl_nil,pos]
    change (Memory.mk (m.blocks.push (some (thisBlock cls a))) m.scopes).expire m.blocks.size = _
    simp only [Memory.expire,Array.size_push,Memory.retire,pos]
    change Memory.mk ((m.blocks.push _).setIfInBounds m.blocks.size none) m.scopes = _
    simp [Array.setIfInBounds,Array.set_push]
  rw [← expire]
  apply To.leave
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  simp [Memory.actions,frame,empty]

end Theseus.Logic.Object

namespace Theseus.Logic.Counter
open Object Iris Iris.BI
local bi (IProp CppGF)
set_option maxHeartbeats 1200000

namespace Site
variable (c : Site) (n : Int) (d : Nat) (sc : List Scope)

abbrev entered := frame "Counter" (addr c.root) (c.mem n d sc)

theorem enter {fn : String} {result : Ty} {body : Stmt} {i : Info} {k : Code} {vs : Stack}
    (plain : isVirtual fn = false)
    (defn : counter.funcs.find? (·.name == fn) =
      some ⟨fn,[⟨"this",.ptr ty,false⟩],result,body,false⟩)
    (header : c.Header) (ok : Ordinary k) (runtime : Runtime sc) (room : c.bs.size + d < 2^31) :
    To counter (.live (.invoke i fn [0] :: k) (.ptr (addr c.root) :: vs) (c.mem n d sc))
      (.live (.exec body :: .endCall fn result :: k) vs (c.entered n d sc)) := by
  have el : (c.mem n d sc).element (addr c.root) = .ok (owner c.id c.value c.gen) :=
    c.element n d sc header
  have obj : (c.mem n d sc).recordAt (addr c.root) =
      .ok (addr c.root,owner c.id c.value c.gen) := by
    simp [Memory.recordAt,el,owner,Bind.bind,Except.bind,Pure.pure,Except.pure]
    exact ⟨rfl,rfl⟩
  have ptr : (c.mem n d sc).receiver (.ptr (addr c.root)) =
      .ok (addr c.root,owner c.id c.value c.gen) := by
    simp [Memory.receiver,Memory.deref,el,Bind.bind,Except.bind,Pure.pure,Except.pure]
    exact obj
  refine enter_method (cls := "Counter") plain defn ok ?_ ?_ ?_ ?_ ?_
  · change (sc.findSome? Scope.constantStart).isSome = false
    rw [show sc.findSome? Scope.constantStart = none from runtime]
    rfl
  · rw [mem_size]; exact room
  · simp [Memory.mostDerived,ptr,owner,el,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · simp [Memory.checkCall,Memory.receiver,obj,owner,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · simp [Memory.recordName,ptr,owner,ty,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem field_live (runtime : Runtime sc) :
    HasInt (c.entered n d sc).enter (addr c.value) (member c.root c.gen n) n := by
  refine (c.live n d sc runtime).transport ?_ runtime
  have lt : c.value < (c.mem n d sc).blocks.size := (c.live n d sc runtime).bound
  exact Array.getElem?_push.trans (ite_eq_right (Nat.ne_of_lt lt))

theorem field_eval {i j k l : Info} (header : c.Header) :
    let m := (c.entered n d sc).enter
    Eval counter (.member i (.unary j "*" false
      (.cast k "LValueToRValue" (.var l "this"))) "d1") m (.loc (addr c.value)) m := by
  intro m
  let a := addr c.root
  let t := addr (c.mem n d sc).blocks.size
  have nz : t.block ≠ 0 := by
    change (c.mem n d sc).blocks.size ≠ 0
    rw [mem_size]
    have := c.bound
    omega
  have ht : m.blocks[t.block]? = some (some (thisBlock "Counter" a)) := by
    simp [m,t,addr,entered,frame,Memory.enter,a]
  have load : m.load (.loc t) = .ok (.ptr a) := by
    simp only [Memory.load,Memory.element,Memory.storageAt,nz,ht,↓reduceIte]
    rfl
  have hp : m.blocks[c.root]? = some (some (owner c.id c.value c.gen)) := by
    have lt : c.root < (c.mem n d sc).blocks.size := by
      rw [mem_size]
      have := c.root_bound
      omega
    change ((c.mem n d sc).blocks.push _)[c.root]? = _
    rw [Array.getElem?_push,ite_eq_right (Nat.ne_of_lt lt)]
    exact c.root_present n d header
  have el : m.element a = .ok (owner c.id c.value c.gen) := by
    simp [Memory.element,Memory.storageAt,a,addr,hp,c.valid,owner]
  refine Eval.member (v := .loc a) (Eval.dereference (v := .ptr a)
    (Eval.cast (Eval.var (v := .loc t) rfl) (by decide) load) ?_) ?_
  · simp [Memory.designate,Memory.deref,el,owner,Bind.bind,Except.bind,Pure.pure,Except.pure]
    exact fun _ => rfl
  · simp [Memory.member,Memory.recordAt,el,owner,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl

theorem field_put (runtime : Runtime sc) (z : Int) :
    putInt (c.entered n d sc).enter (addr c.value) (member c.root c.gen n) z =
      (c.entered z d sc).enter := by
  have lt : c.value < (c.mem n d sc).blocks.size := (c.live n d sc runtime).bound
  have lt' : c.value < ((c.mem n d sc).blocks.push (some (thisBlock "Counter" (addr c.root)))).size := by
    rw [Array.size_push]
    omega
  unfold entered
  rw [← c.update n d sc z]
  unfold addr at lt'
  simp only [Memory.enter,frame,putInt,addr,Array.size_set,Array.setIfInBounds,lt,lt',
    Array.set_push,↓reduceDIte]

end Site

theorem inc_spec (c : Site) : IncSpec counter c.view := by
  intro n _ hi γ i k vs sc d ok runtime room
  apply Triple.inspect (representation γ c n d sc)
  rintro ⟨present,_,_,_⟩
  have header : c.Header := (c.root_preserved n d).symm.trans present
  refine Triple.lift (v := []) (e := .value .unit) (m' := c.mem (n+1) (d+1) sc) ?_ ?_
  · refine (c.enter (fn := inc) (result := .void) (body := counter.funcs[1]!.body)
      n d sc rfl rfl header ok runtime room).trans ?_
    let K := Instr.leave :: .endCall inc .void :: k
    let expr := match counter.funcs[1]!.body with
      | .seq [.block [.eval e]] => e
      | _ => default
    have live := c.field_live n d sc runtime
    have step : Exec counter (.eval expr) (c.entered n d sc).enter (c.entered (n+1) d sc).enter := by
      rw [← c.field_put n d sc runtime (n+1)]
      exact Exec.discard (Eval.preinc (c.field_eval n d sc header) rfl live.modifiable live.load hi (live.write _))
    refine To.step (u := .live (.exec (.block [.eval expr]) :: .endCall inc .void :: k)
      vs (c.entered n d sc)) rfl rfl ?_
    refine To.step (u := .live (.exec (.eval expr) :: K) vs (c.entered n d sc).enter) rfl rfl ?_
    refine (step K vs).trans ((To.leave rfl).trans ?_)
    refine To.step (u := .live (.leave :: k) (.unit :: vs) (c.entered (n+1) d sc)) rfl rfl ?_
    exact receiver_leave (m := c.mem (n+1) d sc) (cls := "Counter") (a := addr c.root)
  · unfold View.post
    simp only [show c.view.own = (fun γ => CounterRep γ c) from rfl]
    iintro H
    imod c.update_resources n d sc γ runtime (n+1) $$ H with ⟨W,X⟩
    imodintro
    iframe
    ipureintro
    simp

theorem read_spec (c : Site) : ReadSpec counter c.view := by
  intro n _ γ i k vs sc d ok runtime room
  apply Triple.inspect (representation γ c n d sc)
  rintro ⟨present,_,_,_⟩
  have header : c.Header := (c.root_preserved n d).symm.trans present
  refine Triple.lift (v := []) (e := .value (.num n)) (m' := c.mem n (d+1) sc) ?_ ?_
  · refine (c.enter (fn := read) (result := .int) (body := counter.funcs[2]!.body)
      n d sc rfl rfl header ok runtime room).trans ?_
    let K := Instr.leave :: .endCall read .int :: k
    let expr := match counter.funcs[2]!.body with
      | .seq [.block [.ret (some e)]] => e
      | _ => default
    have step : Eval counter expr (c.entered n d sc).enter (.num n) (c.entered n d sc).enter :=
      Eval.load (c.field_eval n d sc header) (c.field_live n d sc runtime)
    refine To.step (u := .live (.exec (.block [.ret (some expr)]) :: .endCall read .int :: k)
      vs (c.entered n d sc)) rfl rfl ?_
    refine To.step (u := .live (.exec (.ret (some expr)) :: K) vs (c.entered n d sc).enter) rfl rfl ?_
    refine (To.ret step).trans ?_
    change To counter (.live (.leave :: .jump .ret :: .endCall read .int :: k)
      (.num n :: vs) (c.entered n d sc).enter) _
    refine (To.leave rfl).trans ?_
    refine To.step (u := .live (.leave :: k) (.num n :: vs) (c.entered n d sc)) rfl rfl ?_
    exact receiver_leave (m := c.mem n d sc) (cls := "Counter") (a := addr c.root)
  · unfold View.post
    simp only [show c.view.own = (fun γ => CounterRep γ c) from rfl]
    have keep : world γ (c.mem n d sc) ⊢ world γ (c.mem n (d+1) sc) := by
      apply world_transfer
      intro j b y h
      refine h.transport ?_ runtime
      have lt : j < (c.mem n d sc).blocks.size := h.bound
      change ((c.mem n d sc).blocks.push none)[j]? = _
      rw [Array.getElem?_push,ite_eq_right (Nat.ne_of_lt lt)]
    iintro ⟨W,X⟩
    ihave W := keep $$ W
    imodintro
    iframe
    ipureintro
    simp

end Theseus.Logic.Counter
