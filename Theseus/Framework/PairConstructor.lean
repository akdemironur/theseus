import Theseus.Framework.Construct
import Theseus.Library.Direct
import Theseus.Library.Initializer

/-! Direct record constructors with two by-value scalar arguments.
    Initializer execution and the concrete frame representation remain
    obligations on the layout. The ordinary and implicit return, argument
    order and destructor registration are handled by this rule. -/

namespace Theseus.Framework.RecordPair
open Logic Logic.Indexed Library.Method

structure Parameters where
  cls : String
  root : Addr
  first : Param
  x : Value
  second : Param
  y : Value

def params (a : Parameters) :=
  [⟨"this",.ptr (.record a.cls),false⟩,a.first,a.second]

def scope (a : Parameters) (n : Nat) : Scope :=
  {names := [(a.second.id,⟨n+2,0⟩),(a.first.id,⟨n+1,0⟩),("this",⟨n,0⟩)],
   owned := [n+2,n+1,n]}

def extend (a : Parameters) (bs : Object.StorageMap) :=
  ((bs.push (some (self a.cls a.root))).push (some (param a.first.ty a.x))).push
    (some (param a.second.ty a.y))

def activation (a : Parameters) (m : Memory) : Memory :=
  ⟨extend a m.blocks,scope a m.blocks.size :: m.scopes⟩

variable {p : Program} {m : Memory} {a : Parameters} {d : Definition p}
  {k : Code} {vs : Stack} {b : Block}

theorem bindValue {v : Value} {x : Param} (direct : x.isRef = false)
    (scalar : Memory.scalarElement x.ty = true) :
    bindParam m x v = m.bind x.id false v (some x.ty) := by
  simp only [bindParam,direct,Bool.false_eq_true,ite_false]
  cases t : x.ty <;> rw [t] at scalar <;> first | rfl | contradiction

theorem enter (shape : d.fn.params = params a)
    (returns : d.fn.result = .void) (plain : d.fn.nonThrowing = false)
    (direct : Direct m a.root b a.cls)
    (room : m.blocks.size + 3 ≤ 2^31)
    (val1 : a.first.isRef = false) (val2 : a.second.isRef = false)
    (t : Memory.scalarElement a.first.ty = true) (u : Memory.scalarElement a.second.ty = true) :
    enterFunction p d.key [.ptr a.root,a.x,a.y] k vs m =
      .ok (.live (.exec d.fn.body :: .endCall d.key .void :: k) vs (activation a m)) := by
  have runtime : m.inConstant = false := by simp [Memory.inConstant,direct.runtime]
  let one : Memory :=
    ⟨m.blocks.push (some (self a.cls a.root)),
     {names := [("this",⟨m.blocks.size,0⟩)],owned := [m.blocks.size]} :: m.scopes⟩
  let two : Memory :=
    ⟨one.blocks.push (some (param a.first.ty a.x)),
     {names := [(a.first.id,⟨m.blocks.size+1,0⟩),("this",⟨m.blocks.size,0⟩)],
      owned := [m.blocks.size+1,m.blocks.size]} :: m.scopes⟩
  have start : bindParam m.enter ⟨"this",.ptr (.record a.cls),false⟩ (.ptr a.root) =
      .ok one := by
    have space : ¬ m.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,Memory.enter,space,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  have first : bindParam one a.first a.x = .ok two := by
    have count : one.blocks.size = m.blocks.size+1 := Array.size_push ..
    have space : ¬ one.blocks.size ≥ 2^31 := by omega
    rw [bindValue val1 t]
    simp [Memory.bind,Memory.reserve,space,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [count]
    rfl
  have second : bindParam two a.second a.y = .ok (activation a m) := by
    have count : two.blocks.size = m.blocks.size+2 := by simp [two,one]
    have space : ¬ two.blocks.size ≥ 2^31 := by omega
    rw [bindValue val2 u]
    simp [Memory.bind,Memory.reserve,space,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [count]
    rfl
  simp [enterFunction,d.found,shape,returns,plain,params,runtime,direct.recordName,
    List.foldlM,start,first,second,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem release (a : Parameters) (m : Memory) :
    (activation a m).leave = padded m 3 := by
  let top : Memory := ⟨extend a m.blocks,m.scopes⟩
  let mid : Memory := {top with blocks := top.blocks.setIfInBounds (m.blocks.size+2) none}
  let last : Memory := {mid with blocks := mid.blocks.setIfInBounds (m.blocks.size+1) none}
  have third : top.blocks[m.blocks.size+2]? = some (some (param a.second.ty a.y)) := by
    simp only [top,extend,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have second : mid.blocks[m.blocks.size+1]? = some (some (param a.first.ty a.x)) := by
    simp only [mid,top,extend,Array.getElem?_push,Array.getElem?_setIfInBounds_ne (by omega : m.blocks.size+2 ≠ m.blocks.size+1),Array.size_push]
    repeat' first | rfl | omega | split
  have first : last.blocks[m.blocks.size]? = some (some (self a.cls a.root)) := by
    simp only [last,mid,top,extend,Array.getElem?_push,Array.getElem?_setIfInBounds_ne (by omega : m.blocks.size+2 ≠ m.blocks.size),Array.getElem?_setIfInBounds_ne (by omega : m.blocks.size+1 ≠ m.blocks.size),Array.size_push]
    repeat' first | rfl | omega | split
  change Library.Method.release (Library.Method.release
    (Library.Method.release top (m.blocks.size+2)) (m.blocks.size+1)) m.blocks.size = _
  rw [release_param third]
  change Library.Method.release (Library.Method.release mid (m.blocks.size+1)) m.blocks.size = _
  rw [release_param second]
  change Library.Method.release last m.blocks.size = _
  rw [release_param (t := .ptr (.record a.cls)) first]
  simp (disch := omega) [last,mid,top,extend,Array.setIfInBounds,Array.set_push,
    padded,Object.holes,Nat.add_assoc]


def canonical (name : String) :=
  match name.toList with
  | '{' :: '}' :: cs => String.ofList cs
  | _ => name

variable {i : Info} {r : Layout p} {dest started out built : Memory} {l e : Expr}
  {id : String}

def callTail (r : Layout p) (a : Parameters) (i : Info) (id : String) (k : Code) :=
  Instr.register (r.record.dtor.getD "") (.loc a.root) ::
    .initLocal i ⟨id,.record a.cls,false⟩ a.root :: k

theorem execute (a : Parameters) (r : Layout p) (d : Definition p)
    (decl : m.reserveLocal ⟨id,.record a.cls,false⟩ = .ok (dest,a.root))
    (left : Eval p l dest a.x dest) (right : Eval p e dest a.y dest)
    (type : i.ty = .record a.cls)
    (layout : r.owner = a.cls)
    (start : dest.beginRecord r.record.fields (some (.record a.cls)) p.records none none false
      (some a.root) = .ok (started,.loc a.root))
    (simple : rowSetup i (.loc a.root) r.record.fields started = .ok [])
    (real : canonical d.key = d.key) (key : d.key.isEmpty = false)
    (shape : d.fn.params = params a)
    (returns : d.fn.result = .void) (plain : d.fn.nonThrowing = false)
    (direct : Direct started a.root b a.cls)
    (room : started.blocks.size + 3 ≤ 2^31)
    (val1 : a.first.isRef = false) (val2 : a.second.isRef = false)
    (t : Memory.scalarElement a.first.ty = true) (u : Memory.scalarElement a.second.ty = true)
    (notMain : d.key ≠ "main")
    (body : Exec p d.fn.body (activation a started) (activation a built))
    (publish : (padded built 3).onExit (r.record.dtor.getD "") (.loc a.root) = out)
    (live : out.phaseAt a.root.block = some .live) :
    Exec p (.seq [.decl ⟨id,.record a.cls,false⟩ (.construct i d.key [l,e])]) m out := by
  intro k vs
  let K := Instr.initLocal i ⟨id,.record a.cls,false⟩ a.root :: k
  let tail := callTail r a i id k
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval (.construct i d.key [l,e]) :: K) vs dest) ?_ rfl ?_
  · change [startLocal ⟨id,.record a.cls,false⟩ (.construct i d.key [l,e]) k vs m] = _
    simp only [startLocal,decl]
    rfl
  have launch : constructorBody p i d.key r.record (.loc a.root) [a.x,a.y] vs tail started =
      .ok (.live (.exec d.fn.body :: .endCall d.key .void :: .drop :: tail) vs
        (activation a started)) := by
    unfold constructorBody
    rw [simple]
    change (if (canonical d.key).isEmpty then _ else _) = _
    rw [real,key]
    change (started.address (.loc a.root)).bind (fun ptr =>
      enterFunction p (canonical d.key) [ptr,a.x,a.y] (.drop :: tail) vs started) = _
    rw [direct.address,real]
    exact enter shape returns plain direct room val1 val2 t u
  have startCtor : ∀ order args, gather order args = ([a.x,a.y],vs) →
      launchCtor p i d.key order K args dest false =
        .live (.exec d.fn.body :: .endCall d.key .void :: .drop :: tail) vs
          (activation a started) := by
    intro order args gathered
    change constructObject p i d.key order K args dest false = _
    have record := r.found
    rw [layout] at record
    unfold constructObject
    rw [type]
    simp only [record,gathered]
    change Theseus.checked i ((dest.beginRecord r.record.fields (some (.record a.cls))
      p.records none none false (some a.root)).bind (fun result =>
      constructorBody p i d.key r.record result.2 [a.x,a.y] vs
        (.register (r.record.dtor.getD "") result.2 :: K) result.1)) = _
    rw [start]
    exact congrArg (Theseus.checked i) launch
  refine (Library.Initializer.two left right startCtor).trans ((body _ _).trans ?_)
  refine To.step (u := .live (.leave :: .drop :: tail) (.unit :: vs) (activation a built))
    ?_ rfl ?_
  · change [fallthrough _ _ _ _ _] = _
    simp [fallthrough,notMain]; rfl
  refine (To.leave ?_).trans ?_
  · simp [Memory.actions,activation,scope,Memory.interleaveExits]
  rw [release]
  refine To.step (u := .live tail vs (padded built 3)) rfl rfl ?_
  refine (To.register _ _).trans ?_
  rw [publish]
  refine Segment.one ?_ rfl
  change [finishLocal i ⟨id,.record a.cls,false⟩ a.root k (.loc a.root :: vs) out] = _
  have same : (Value.loc a.root == Value.loc a.root) = true := by
    change ((a.root.block == a.root.block) && (a.root.index == a.root.index)) = true
    simp
  simp only [finishLocal,pop,Theseus.checked,same,live,Bind.bind,Except.bind]
  rfl


theorem receiver (positive : m.blocks.size ≠ 0) (cell : (activation a m).element a.root = .ok b)
    (direct : b.elements = none)
    (named : (activation a m).lookup "this" = .ok (.loc ⟨m.blocks.size,0⟩)) :
    fieldOwner (activation a m) none = .ok (.loc a.root) := by
  have present : (activation a m).blocks[m.blocks.size]? = some (some (self a.cls a.root)) := by
    simp only [activation,extend,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have read : (activation a m).load (.loc ⟨m.blocks.size,0⟩) = .ok (.ptr a.root) := by
    simp only [Memory.load,Memory.element,Memory.storageAt,present,positive,↓reduceIte]
    rfl
  simp only [fieldOwner,named,read,Memory.deref,cell,direct,Bind.bind,Except.bind]
  rfl

theorem readFirst {j : Info} {name : String}
    (readable : a.x ≠ .uninit)
    (hit : (activation a m).lookup name = .ok (.loc ⟨m.blocks.size+1,0⟩)) :
    Eval p (.cast i "LValueToRValue" (.var j name)) (activation a m) a.x (activation a m) := by
  have present : (activation a m).blocks[m.blocks.size+1]? = some (some (param a.first.ty a.x)) := by
    simp only [activation,extend,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  refine Eval.cast (Eval.var hit) (by decide) ?_
  change (activation a m).load (.loc ⟨m.blocks.size+1,0⟩) = _
  simp only [Memory.load,Memory.element,Memory.storageAt,present,Nat.succ_ne_zero,↓reduceIte]
  cases eq : a.x <;> first | rfl | contradiction

theorem readSecond {j : Info} {name : String}
    (readable : a.y ≠ .uninit)
    (hit : (activation a m).lookup name = .ok (.loc ⟨m.blocks.size+2,0⟩)) :
    Eval p (.cast i "LValueToRValue" (.var j name)) (activation a m) a.y (activation a m) := by
  have present : (activation a m).blocks[m.blocks.size+2]? = some (some (param a.second.ty a.y)) := by
    simp only [activation,extend,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  refine Eval.cast (Eval.var hit) (by decide) ?_
  change (activation a m).load (.loc ⟨m.blocks.size+2,0⟩) = _
  simp only [Memory.load,Memory.element,Memory.storageAt,present,Nat.succ_ne_zero,↓reduceIte]
  cases eq : a.y <;> first | rfl | contradiction

theorem member {root : Addr} {name : String} {t : Ty} {v : Value} {ss : List Stmt}
    (owner : fieldOwner m none = .ok (.loc root))
    (write : m.initField (.loc root) ⟨name,t,false⟩ v = .ok built)
    (read : Eval p e m v m)
    (scalar : Memory.scalarElement t = true)
    (simple : ∀ k vs, evalField none ⟨name,t,false⟩ e k vs m =
      .live (.eval e :: .initField e.info none ⟨name,t,false⟩ :: k) vs m)
    (rest : ExecList p ss built out) :
    ExecList p (.fieldInit ⟨name,t,false⟩ e :: ss) m out :=
  .cons (Library.Initializer.scalar read scalar simple owner write) rest

macro "cpp_pair_member " owner:term:arg " using " write:term:arg : tactic =>
  `(tactic| (
    apply member $owner $write
    case scalar => rfl
    case simple => intros; rfl
    case read =>
      first
      | exact Eval.lit
      | (apply readFirst (by intro h; cases h); rfl)
      | (apply readSecond (by intro h; cases h); rfl)))

end Theseus.Framework.RecordPair
