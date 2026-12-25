import Theseus.Framework.StackExtension
import Theseus.Library.OneField
import Theseus.Framework.NestedCall

/-! A reserved automatic object with one pointer field, before construction.
The member address depends on the memory after argument evaluation.
Construction never assumes that the member immediately follows the root. -/
namespace Theseus.Framework
open Logic Logic.Indexed Library.Method

structure Destination where
  (cls localId fieldId destructor : String)
  pointee : Ty
  root : Nat
  scope : Scope
  outer : List Scope

namespace Destination
open Library.OneField

variable (d : Destination)

def site (m : Memory) : Site := ⟨d.cls,d.localId,d.fieldId,d.root,m.blocks.size⟩
def loc : Addr := ⟨d.root,0⟩
def binding : Param := ⟨d.localId,.record d.cls,false⟩
def memberName : Param := ⟨d.fieldId,.ptr d.pointee,false⟩
def record : Record := {name := d.cls,fields := [d.memberName],dtor := some d.destructor}

def reserved : Block :=
  {storage := .auto, size := 1, ty := some (.record d.cls), fill := .uninit, cells := ∅
   phase := .reserved, localDecl := some d.localId}

private def placeholder : Block :=
  {storage := .member, phase := .reserved, ty := some (.ptr d.pointee), size := 1
   fill := .uninit, cells := ∅, position := some (d.root,0)}

def named : Scope :=
  {d.scope with names := (d.localId,d.loc) :: d.scope.names, owned := d.root :: d.scope.owned}

def registered := Memory.schedule d.named d.loc d.destructor

def provisional (m : Memory) (field : Block) : Memory :=
  ⟨(m.blocks.setIfInBounds d.root (some ((d.site m).header .constructing))).push (some field),
   m.scopes⟩

def start (m : Memory) := d.provisional m d.placeholder

def initialized (m : Memory) (v : Value) :=
  d.provisional m (member d.root 0 (.ptr d.pointee) v)

def published (m : Memory) (v : Value) (n : Nat) : Memory :=
  ⟨Object.holes ((m.blocks.setIfInBounds d.root (some ((d.site m).header .live))).push
    (some (member d.root 0 (.ptr d.pointee) v))) n,d.registered :: d.outer⟩

structure Reserved (m : Memory) : Prop where
  nz : d.root ≠ 0
  scopes : m.scopes = d.named :: d.outer
  present : m.blocks[d.root]? = some (some d.reserved)
  runtime : m.constantFloor = none

variable {d} {m : Memory} {j : Nat} {p : Program}

namespace Reserved

theorem bound (h : d.Reserved m) : d.root < m.blocks.size :=
  (Array.getElem?_eq_some_iff.mp h.present).choose

theorem keep (h : d.Reserved m) {a : Addr} {c : Block} {g : Nat} {t : Ty} {w : Value}
    (cell : Slot m a c g t .live w) (apart : a.block ≠ d.root) (v : Value) :
    d.Reserved (put m a c v) :=
  ⟨h.nz,h.scopes,by simp [put,apart,h.present],cell.runtime⟩

theorem header (h : d.Reserved m) (b : Block) :
    (d.provisional m b).blocks[d.root]? = some (some ((d.site m).header .constructing)) := by
  simp [provisional,Array.getElem?_push,h.bound,Nat.ne_of_lt h.bound]

theorem direct (h : d.Reserved m) :
    Direct (d.start m) d.loc ((d.site m).header .constructing) d.cls :=
  ⟨h.nz,h.header _,Nat.zero_lt_one,rfl,.inr (.inr rfl),rfl,rfl,rfl,h.runtime⟩

theorem unchanged (_h : d.Reserved m) (lt : j < m.blocks.size) (apart : j ≠ d.root) :
    (d.start m).blocks[j]? = m.blocks[j]? := by
  simp [start,provisional,Array.getElem?_push,apart.symm,Nat.ne_of_lt lt]

theorem commute (h : d.Reserved m) {a : Addr} {c : Block} {g : Nat} {t : Ty} {w : Value}
    (cell : Slot m a c g t .live w) (apart : a.block ≠ d.root) (v : Value) :
    put (d.start m) a c v = d.start (put m a c v) := by
  have lt := (Array.getElem?_eq_some_iff.mp cell.present).choose
  have size : (put m a c v).blocks.size = m.blocks.size := by simp [put]
  have same : d.site (put m a c v) = d.site m := by simp only [site,size]
  unfold start provisional
  rw [same]
  simp only [put,Array.setIfInBounds_comm _ _ apart]
  simp (disch := omega) [Array.setIfInBounds,Array.set_push,h.bound,lt,Nat.lt_succ_of_lt lt]

theorem beginRecord (h : d.Reserved m) (ordinary : Memory.isBaseSlot d.memberName = false)
    (layout : Memory.layout p.records (p.records.length+1) d.record.fields =
      .ok ⟨8,8,[(0,8)]⟩) (room : m.blocks.size < 2^31) :
    m.beginRecord d.record.fields (some (.record d.cls)) p.records none none false (some d.loc) =
      .ok (d.start m,.loc d.loc) := by
  have elem : m.element d.loc = .ok d.reserved := by
    simp [Memory.element,Memory.storageAt,loc,h.nz,h.present,reserved]
  have storage : m.storageAt d.loc = .ok d.reserved := by
    simp [Memory.storageAt,loc,h.nz,h.present]
  have held : m.retainedMember? (some d.loc) = none := by
    simp [Memory.retainedMember?,loc,h.present,reserved]
  rw [Memory.beginRecord,held]
  simp only [Memory.record,h.scopes,Bind.bind,Except.bind,Pure.pure,Except.pure,layout,
    elem,storage,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  have dest : (d.loc.index == 0 && d.reserved.phase == Phase.reserved &&
      d.reserved.ty == some (.record d.cls) && (d.reserved.storage == Storage.member ||
      d.named.owned.contains d.loc.block)) = true := by
    simp [loc,reserved,named]
    exact ⟨rfl,show (d.cls == d.cls) = true by simp⟩
  rw [ite_eq_left dest]
  have add : m.reserveMember (.ptr d.pointee) (d.root,0) 8 false =
      .ok (⟨m.blocks.push (some d.placeholder),m.scopes⟩,(d.site m).field) := by
    have limit : ¬ m.blocks.size ≥ 2^31 := by omega
    simp [Memory.reserveMember,Memory.reserve,limit]
    rfl
  unfold memberName at ordinary
  simp only [record,List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,List.foldlM_nil,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show d.loc.block = d.root by rfl,
    memberName,add,ordinary,Bool.false_eq_true,↓reduceIte]
  simp [start,provisional,h.scopes,reserved,show (Storage.auto == Storage.auto) = true by rfl,
    Array.setIfInBounds,Array.set_push,h.bound,Nat.lt_succ_of_lt h.bound]
  rfl

end Reserved

theorem size (d : Destination) (m : Memory) :
    (d.start m).blocks.size = m.blocks.size + 1 := by simp [start,provisional]

/-! Materialize one pointer member in a reserved destination. The initializer
can invoke a function before writing the member. Its expired stack slots are
retained in program order, including while installing the member. -/

open Library.OneField Library.Method Logic Logic.Indexed

variable {d : Destination} {m : Memory} {p : Program} {arg : Arg} {fn : String}
  {e : Expr} {n : Nat} {vs stack : Stack} {k : Code} {order : List Nat} {i : Info}

def resume (d : Destination) (i : Info) (k : Code) : Code :=
  .register d.destructor (.loc d.loc) :: .initLocal i d.binding d.loc :: k

def finish (d : Destination) (i : Info) (fn : String) (k : Code) : Code :=
  .exec (.block []) :: .endCall fn .void :: .barrier :: .drop :: d.resume i k

def context (d : Destination) (arg : Arg) (n : Nat) : Extension :=
  (Extension.call d.cls d.loc arg).thenDo (.holes n)

def source (d : Destination) (e : Expr) : Stmt := .seq [.fieldInit d.memberName e,.block []]

structure Constructor (d : Destination) (p : Program) (fn : String) (arg : Arg) (e : Expr) : Prop where
  code : p.funcs.find? (·.name == fn) =
    some ⟨fn,⟨"this",.ptr (.record d.cls),false⟩ :: arg.params,.void,d.source e,true⟩
  layout : p.records.find? (·.name == d.cls) = some d.record
  abi : Memory.layout p.records (p.records.length+1) d.record.fields = .ok ⟨8,8,[(0,8)]⟩
  field : Memory.isBaseSlot d.memberName = false
  explicit : (match fn.toList with | '{' :: '}' :: cs => String.ofList cs | _ => fn) = fn
  named : fn.isEmpty = false
  notMain : fn ≠ "main"
  distinct : arg.distinct
  simple : ∀ k vs m, evalField none d.memberName e k vs m =
    .live (.eval e :: .initField e.info none d.memberName :: k) vs m

theorem Constructor.startup (defn : d.Constructor p fn arg e) (h : d.Reserved m)
    (ty : i.ty = .record d.cls) (args : gather order stack = (arg.values,vs))
    (valid : arg.valid (d.start m)) (room : m.blocks.size + 1 + arg.cost ≤ 2^31) :
    To p (.live (.construct i fn order :: .initLocal i d.binding d.loc :: k) stack m)
      (.live (.eval e :: .initField e.info none d.memberName :: d.finish i fn k) vs
        (frame d.cls d.loc arg (d.start m))) := by
  have call := enterFunction_eq (arg := arg) (k := .drop :: d.resume i k) (setup := [])
    (vs := vs) defn.code h.direct.runtime (by rw [size]; exact room) valid h.direct.recordName
  have enter : constructorBody p i fn d.record (.loc d.loc) arg.values vs
      (d.resume i k) (d.start m) = .ok (.live
        (.exec (d.source e) :: .endCall fn .void :: .barrier :: .drop :: d.resume i k)
        vs (frame d.cls d.loc arg (d.start m))) := by
    simp only [constructorBody,show rowSetup i (.loc d.loc) d.record.fields (d.start m) =
      .ok [] by rfl,h.direct.address,Bind.bind,Except.bind]
    have plain := defn.explicit
    generalize fn.toList = cs at plain ⊢
    split at plain
    · simp only [plain,defn.named,Bool.false_eq_true,↓reduceIte]
      exact call
    · simp only [defn.named,Bool.false_eq_true,↓reduceIte]
      exact call
  refine To.step (u := .live (.exec (d.source e) :: .endCall fn .void :: .barrier :: .drop ::
      d.resume i k) vs (frame d.cls d.loc arg (d.start m))) ?_ rfl ?_
  · change [constructObject p i fn order (.initLocal i d.binding d.loc :: k) stack m false] = _
    simp only [constructObject,ty,defn.layout,args]
    change [Theseus.checked i ((m.beginRecord d.record.fields (some (.record d.cls)) p.records
      none none false (some d.loc)).bind (fun next => constructorBody p i fn d.record next.2
        arg.values vs (.register d.destructor next.2 :: .initLocal i d.binding d.loc :: k) next.1))] = _
    rw [h.beginRecord defn.field defn.abi (by omega)]
    exact congrArg (fun t => [Theseus.checked i t]) enter
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.evalField none d.memberName e :: d.finish i fn k) vs
    (frame d.cls d.loc arg (d.start m))) rfl rfl ?_
  exact Segment.one (congrArg (fun t => [t]) (defn.simple _ _ _)) rfl

namespace Reserved

theorem owner (h : d.Reserved m) (free : arg.distinct) :
    fieldOwner ((d.context arg n).apply (d.start m)) none = .ok (.loc d.loc) := by
  let base := frame d.cls d.loc arg (d.start m)
  let a : Addr := ⟨(d.start m).blocks.size,0⟩
  have name : (padded base n).lookup "this" = .ok (.loc a) := by
    cases arg <;> simp only [Arg.distinct] at free
    · rfl
    all_goals
      simp [padded,base,frame,Library.Method.scope,Arg.names,Memory.lookup,List.lookup,
        beq_eq_false_iff_ne.mpr (Ne.symm free)]
      rfl
  have self : base.blocks[a.block]? = some (some (Library.Method.self d.cls d.loc)) := by
    cases arg <;> simp [a,base,frame,Arg.attach,Array.getElem?_push]
  have read : (padded base n).load (.loc a) = .ok (.ptr d.loc) := by
    have atSelf := ((Extension.holes n).prior _ _
      (Array.getElem?_eq_some_iff.mp self).choose).trans self
    have nz : a.block ≠ 0 := by simp [a,size]
    change ((Extension.holes n).apply base).load _ = _
    simp only [Memory.load,Memory.element,Memory.storageAt,nz,atSelf,↓reduceIte]
    rfl
  have receiver : (padded base n).element d.loc =
      .ok ((d.site m).header .constructing) := ((d.context arg n).direct h.direct).element
  change fieldOwner (padded base n) none = _
  simp only [fieldOwner,name,read,Memory.deref,receiver,Bind.bind,Except.bind]
  rfl

theorem install (h : d.Reserved m) (f : Extension) (v : Value) :
    (f.apply (d.start m)).initScalar (d.site m).field v = .ok (f.apply (d.initialized m v)) := by
  have lt : m.blocks.size < (d.start m).blocks.size := by rw [size]; omega
  have block : (f.apply (d.start m)).blocks[(d.site m).field.block]? = some (some d.placeholder) :=
    (f.prior _ _ lt).trans (by simp only [start,provisional,Array.getElem?_push,Array.size_setIfInBounds,↓reduceIte])
  have raw : (f.apply (d.start m)).element (d.site m).field = .ok d.placeholder := by
    have nz : (d.site m).field.block ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt h.bound)
    simp only [Memory.element,Memory.storageAt,nz,block,↓reduceIte]
    rfl
  let image := member d.root 0 (.ptr d.pointee) v
  have put : overwrite (d.start m) m.blocks.size (some image) = d.initialized m v := by
    simp [overwrite,start,initialized,provisional,Array.setIfInBounds,Array.set_push,image,h.bound]
  simp only [Memory.initScalar,raw,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rw [ite_eq_left (show (d.site m).field.index = 0 ∧ d.placeholder.size = 1 ∧
    d.placeholder.phase = .reserved ∧ d.placeholder.scalarPrefix = none from ⟨rfl,rfl,rfl,rfl⟩)]
  exact congrArg Except.ok ((f.commute _ _ _ lt).trans (congrArg f.apply put))

theorem store (h : d.Reserved m) (free : arg.distinct) (x : Addr) :
    To p (.live (.initField i none d.memberName :: k) (.ptr x :: vs)
      ((d.context arg n).apply (d.start m)))
      (.live k vs ((d.context arg n).apply (d.initialized m (.ptr x)))) := by
  let f := d.context arg n
  have select := (f.direct h.direct).member (id := d.fieldId)
    (f := ⟨d.fieldId,false,some (d.site m).field,0⟩) (by simp [Site.header,site]) rfl
  have write : (f.apply (d.start m)).initField (.loc d.loc) d.memberName (.ptr x) =
      .ok (f.apply (d.initialized m (.ptr x))) := by
    simp only [Memory.initField,memberName,select,h.install,Bind.bind,Except.bind]
    rfl
  refine Segment.one ?_ rfl
  change [initializeField i none d.memberName k (.ptr x :: vs) (f.apply (d.start m))] = _
  simp [initializeField,pop,Theseus.checked,h.owner free,write,Bind.bind,Except.bind,Pure.pure,
    Except.pure,f]

end Reserved

/-! Publish a live object only after a normal return and destructor
registration. The proof keeps both the dynamic scope and the allocated
root. All private frame and initializer slots become holes. -/

variable {d : Destination} {m out : Memory} {p : Program} {arg : Arg} {fn : String}
  {e : Expr} {n : Nat} {vs stack : Stack} {k : Code} {order : List Nat} {i : Info} {v : Value}

theorem publishedSize (d : Destination) (m : Memory) (v : Value) (n : Nat) :
    (d.published m v n).blocks.size = m.blocks.size + (1+n) := by
  simp [published,Object.holes_size,Nat.add_assoc]

theorem other (d : Destination) {j : Nat} (lt : j < m.blocks.size) (ne : j ≠ d.root) :
    (d.published m v n).blocks[j]? = m.blocks[j]? := by
  unfold published
  rw [Object.holes_at (by simp; omega)]
  simp [Array.getElem?_push,ne.symm,Nat.ne_of_lt lt]

theorem publishedField (d : Destination) (m : Memory) (v : Value) (n : Nat) :
    (d.published m v n).blocks[m.blocks.size]? =
      some (some (member d.root 0 (.ptr d.pointee) v)) := by
  unfold published
  rw [Object.holes_at (by simp)]
  simp only [Array.getElem?_push,Array.size_setIfInBounds,↓reduceIte]

namespace Reserved

theorem publishedHeader (h : d.Reserved m) (v : Value) (n : Nat) :
    (d.published m v n).blocks[d.root]? = some (some ((d.site m).header .live)) := by
  unfold published
  rw [Object.holes_at (by simp; exact Nat.lt_succ_of_lt h.bound)]
  simp [Array.getElem?_push,h.bound,Nat.ne_of_lt h.bound]

theorem publishedRuntime (h : d.Reserved m) (v : Value) (n : Nat) :
    (d.published m v n).constantFloor = none := by
  simpa [Memory.constantFloor,h.scopes,published,registered,Memory.schedule] using h.runtime

theorem register (h : d.Reserved m) (v : Value) (n : Nat) :
    (padded (d.initialized m v) n).onExit d.destructor (.loc d.loc) = d.published m v n := by
  have lt : d.root < (d.initialized m v).blocks.size := by
    simp [initialized,provisional]; exact Nat.lt_succ_of_lt h.bound
  have present : (padded (d.initialized m v) n).blocks[d.loc.block]? =
      some (some ((d.site m).header .constructing)) := (Object.holes_at lt n).trans (h.header _)
  have scopes : (padded (d.initialized m v) n).scopes = d.named :: d.outer := h.scopes
  simp only [Memory.onExit,Memory.markLive,present,scopes]
  have update := congrArg Memory.blocks ((Extension.holes n).commute _ _
    (some ((d.site m).header .live)) lt)
  change Memory.mk (overwrite ((Extension.holes n).apply (d.initialized m v)) d.root
    (some ((d.site m).header .live))).blocks (d.registered :: d.outer) = _
  rw [update]
  simp [published,Extension.holes,overwrite,padded,initialized,provisional,Array.setIfInBounds,
    Array.set_push,h.bound,Nat.lt_succ_of_lt h.bound]

theorem complete (h : d.Reserved m) (notMain : fn ≠ "main") (cost : n = 0 ∨ arg.cost = 1) :
    To p (.live (d.finish i fn k) vs ((d.context arg n).apply (d.initialized m v)))
      (.live k vs (d.published m v (n+arg.cost))) := by
  let post := padded (d.initialized m v) (n+arg.cost)
  let pre := (d.context arg n).apply (d.initialized m v)
  let rest := Instr.barrier :: .drop :: d.resume i k
  have leave : To p (.live (.leave :: rest) (.unit :: vs) pre) (.live rest (.unit :: vs) post) := by
    rcases cost with rfl | one
    · unfold post
      rw [Nat.zero_add]
      exact Library.Method.leave (a := d.loc) (arg := arg) (cls := d.cls)
    · unfold post
      rw [one]
      exact leave_padded one _
  refine Arguments.block.trans ((To.leave rfl).trans ?_)
  refine To.step (u := .live (.leave :: rest) (.unit :: vs) pre) ?_ rfl ?_
  · change [fallthrough fn .void rest vs pre] = _
    simp [fallthrough,notMain]
    rfl
  refine leave.trans ?_
  refine To.step (u := .live (.drop :: d.resume i k) (.unit :: vs) post) rfl rfl ?_
  refine To.step (u := .live (d.resume i k) vs post) rfl rfl ?_
  refine (To.register d.destructor (.loc d.loc)).trans ?_
  unfold post
  rw [h.register]
  refine Segment.one ?_ rfl
  have phase : (d.published m v (n+arg.cost)).phaseAt d.root = some .live := by
    simp [Memory.phaseAt,h.nz,h.publishedHeader]
    rfl
  have same : (Value.loc d.loc == Value.loc d.loc) = true := by
    change ((d.root == d.root) && true) = true
    simp
  change [finishLocal i d.binding d.loc k (.loc d.loc :: vs) _] = _
  simp only [finishLocal,pop,Theseus.checked,phase,same,binding,Bind.bind,Except.bind,
    show d.loc.block = d.root from rfl]
  rfl

end Reserved

def Initializer (d : Destination) (p : Program) (i : Info) (fn : String) (arg : Arg)
    (k : Code) (vs : Stack) (e : Expr) (m out : Memory) (x : Addr) (n : Nat) : Prop :=
  let next := .initField e.info none d.memberName :: d.finish i fn k
  To p (.live (.eval e :: next) vs ((d.context arg 0).apply (d.start m)))
    (.live next (.ptr x :: vs) ((d.context arg n).apply (d.start out)))

/-- Open constructor effect for a call with zero or one explicit argument.
The destination already exists, and evaluating the argument can have
advanced the allocation frontier. The resume code is arbitrary. -/
def Publish (d : Destination) (p : Program) (fn : String) (i : Info) (args : Stack)
    (m out : Memory) (v : Value) (cost : Nat) (k : Code) (vs : Stack) :=
  To p (.live (.construct i fn (List.range args.length) :: .initLocal i d.binding d.loc :: k)
      (args ++ vs) m)
    (.live k vs (d.published out v cost))

theorem build (arg : Arg) (out : Memory) (x : Addr) (n : Nat) (h : d.Reserved m)
    (ctor : d.Constructor p fn arg e)
    (ty : i.ty = .record d.cls) (args : gather order stack = (arg.values,vs))
    (valid : arg.valid (d.start m)) (room : m.blocks.size + 1 + arg.cost ≤ 2^31)
    (cost : n = 0 ∨ arg.cost = 1) (after : d.Reserved out)
    (initial : d.Initializer p i fn arg k vs e m out x n) :
    To p (.live (.construct i fn order :: .initLocal i d.binding d.loc :: k) stack m)
      (.live k vs (d.published out (.ptr x) (n+arg.cost))) :=
  (ctor.startup h ty args valid room).trans (Segment.trans initial
    ((after.store ctor.distinct x).trans (after.complete ctor.notMain cost)))

end Theseus.Framework.Destination
