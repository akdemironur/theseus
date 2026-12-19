import Theseus.Header
import Theseus.Library.Method
import Theseus.Library.Ring.Layout
import Theseus.Logic.GuardLocal

/-! Read-only segments for the four upstream observers. Each invocation
checks the dynamic receiver, enters the imported method, evaluates its
return expression in both permitted operand orders, leaves the block
and call frames, and passes the noexcept barrier. -/

namespace Theseus.Library.Ring
open Logic Logic.Indexed

def sizeName := "_ZNK6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE4sizeEv"
def capacityName := "_ZNK6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE8capacityEv"
def emptyName := "_ZNK6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE5emptyEv"
def fullName := "_ZNK6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE4fullEv"

def sizeId := "field:" ++ ringName ++ "/m_size"
def capacityId := "field:" ++ ringName ++ "/m_capacity"

namespace Source

def info (site : String) (ty : Ty) (cat : Cat := .prvalue) : Info :=
  ⟨ty,cat,"third_party/ring-span-lite/include/nonstd/ring_span.hpp:" ++ site⟩

def readVar (site id : String) (ty : Ty) : Expr :=
  .cast (info site ty) "LValueToRValue" (.var (info site ty .lvalue) id)

def field (site id : String) (ty : Ty) : Expr :=
  .member (info site ty .lvalue)
    (.unary (info site (.record ringName) .lvalue) "*" false
      (readVar site "this" (.ptr (.record ringName)))) id

def read (site id : String) : Expr :=
  .cast (info site .ulong) "LValueToRValue" (field site id .ulong)

def observer (fn : String) (result : Ty) (e : Expr) : Func :=
  ⟨fn,[⟨"this",.ptr (.record ringName),false⟩],result,.seq [.block [.ret (some e)]],true⟩

def empty : Expr :=
  .binary (info "565:16" .bool) "==" (read "565:16" sizeId)
    (.cast (info "565:26" .ulong) "IntegralCast" (.lit (info "565:26" .int) 0))

def full : Expr :=
  .binary (info "570:16" .bool) "==" (read "570:16" sizeId) (read "570:26" capacityId)

variable {p : Program} (link : Header.Linked library p)
include link

theorem size_def : p.funcs.find? (·.name == sizeName) =
    some (observer sizeName .ulong (read "575:16" sizeId)) := link.function rfl
theorem capacity_def : p.funcs.find? (·.name == capacityName) =
    some (observer capacityName .ulong (read "580:16" capacityId)) := link.function rfl
theorem empty_def : p.funcs.find? (·.name == emptyName) =
    some (observer emptyName .bool empty) := link.function rfl
theorem full_def : p.funcs.find? (·.name == fullName) =
    some (observer fullName .bool full) := link.function rfl

end Source

/-- Facts needed about the actual class header. The remaining fields,
    backing storage and surrounding memory stay arbitrary. -/
structure Receiver (m : Memory) (a : Addr) (b : Block) (cls : String) : Prop where
  nz : a.block ≠ 0
  present : m.blocks[a.block]? = some (some b)
  bound : a.index < b.size
  ty : b.ty = some (.record cls)
  phase : b.phase = .live
  elems : b.elements = none
  derived : b.derivedRoot = none
  runtime : m.constantFloor = none

variable {p : Program} {m : Memory} {a : Addr} {b : Block} {cls : String}
  {i : Info} {order : List Nat} {stack vs : Stack} {k : Code}

namespace Receiver

theorem element (h : Receiver m a b cls) : m.element a = .ok b := by
  simp [Memory.element,Memory.storageAt,h.nz,h.present,h.bound]

theorem recordAt (h : Receiver m a b cls) : m.recordAt a = .ok (a,b) := by
  simp [Memory.recordAt,h.element,h.phase,h.elems,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨rfl,rfl⟩

theorem receiver (h : Receiver m a b cls) : m.receiver (.ptr a) = .ok (a,b) := by
  simp [Memory.receiver,Memory.deref,h.element,h.elems,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact h.recordAt

theorem mostDerived (h : Receiver m a b cls) : m.mostDerived (.ptr a) = .ok (.loc a) := by
  simp [Memory.mostDerived,h.receiver,h.derived,h.element,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem checkCall (h : Receiver m a b cls) : m.checkCall (.loc a) = .ok () := by
  simp [Memory.checkCall,show (Phase.live == Phase.constructing) = false from rfl,
    Memory.receiver,h.recordAt,h.phase,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem recordName (h : Receiver m a b cls) : m.recordName (.ptr a) = .ok cls := by
  simp [Memory.recordName,h.receiver,h.ty,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem designate (h : Receiver m a b cls) : m.designate (.ptr a) = .ok (.loc a) := by
  simp [Memory.designate,Memory.deref,h.element,h.phase,h.elems,h.ty,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem inside {arg : Method.Arg} (h : Receiver m a b cls) :
    Receiver (Method.body cls a arg m) a b cls :=
  { h with
    present := (Method.prior (Array.getElem?_eq_some_iff.mp h.present).choose).trans h.present
    runtime := Method.runtime h.runtime }

end Receiver

def Word (m : Memory) (b : Block) (id : String) (n : Nat) : Prop :=
  ∃ f d c g, b.fields.find? (·.id == id) = some f ∧ f.binding = some d ∧
    Slot m d c g .ulong .live (.num n)

abbrev localMem (a : Addr) (m : Memory) := Method.body ringName a .none m

theorem Receiver.field {id : String} {d : Addr} {f : Member} {arg : Method.Arg}
    (h : Receiver m a b ringName) (distinct : arg.distinct)
    (found : b.fields.find? (·.id == id) = some f) (binding : f.binding = some d)
    (site : String) (t : Ty) :
    Eval p (Source.field site id t) (Method.body ringName a arg m) (.loc d)
      (Method.body ringName a arg m) := by
  have inside := h.inside (arg := arg)
  have member : (Method.body ringName a arg m).member (.loc a) id = .ok (.loc d) := by
    simp [Memory.member,inside.recordAt,found,binding,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have room := (Array.getElem?_eq_some_iff.mp h.present).choose
  obtain ⟨_,ht,hp⟩ := Method.receiver (cls := ringName) (a := a) (m := m) distinct (by omega)
  exact Eval.member (Eval.dereference (Eval.cast (Eval.var ht) (by decide) hp)
    inside.designate) member

theorem Receiver.read {id : String} {n : Nat} (h : Receiver m a b ringName)
    (field : Word m b id n) (site : String) :
    Eval p (Source.read site id) (localMem a m) (.num n) (localMem a m) := by
  obtain ⟨f,d,c,g,hf,hd,slot⟩ := field
  exact eval_read (h.field (arg := .none) trivial hf hd site .ulong)
    (Method.slot slot) (by intro e; cases e)

def Observation (p : Program) (m : Memory) (a : Addr) (fn : String) (v : Value) : Prop :=
  ∀ (i : Info) (order : List Nat) (stack vs : Stack) (k : Code),
    gather order stack = ([.ptr a],vs) → Object.Ordinary k → m.blocks.size + 1 ≤ 2^31 →
    To p (.live (.invoke i fn order :: k) stack m)
      (.live k (v :: vs) (Method.padded m 1))

theorem observe {fn : String} {result : Ty} {e : Expr} {v : Value}
    (h : Receiver m a b ringName) (plain : isVirtual fn = false)
    (defn : p.funcs.find? (·.name == fn) = some (Source.observer fn result e))
    (eval : Eval p e (localMem a m) v (localMem a m)) :
    Observation p m a fn v := by
  intro i order stack vs k hd phase space
  refine (Method.enter_checked (arg := .none) (cls := ringName)
    (code := .seq [.block [.ret (some e)]]) (result := result) (barrier := true) plain defn
    (phase _ _) h.runtime space trivial h.mostDerived h.checkCall h.recordName hd).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ((Arguments.ret eval).trans ?_))
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (v :: vs)
    (Method.frame ringName a .none m)) rfl rfl ?_
  exact Method.leave.trans (Segment.one rfl rfl)

variable {n cap : Nat}

theorem size (link : Header.Linked library p) (h : Receiver m a b ringName)
    (count : Word m b sizeId n) : Observation p m a sizeName (.num n) :=
  observe h rfl (Source.size_def link) (h.read count "575:16")

theorem capacity (link : Header.Linked library p) (h : Receiver m a b ringName)
    (limit : Word m b capacityId cap) : Observation p m a capacityName (.num cap) :=
  observe h rfl (Source.capacity_def link) (h.read limit "580:16")

theorem empty (link : Header.Linked library p) (h : Receiver m a b ringName)
    (count : Word m b sizeId n) : Observation p m a emptyName (boolean ((n : Int) == 0)) := by
  refine observe h rfl (Source.empty_def link) ?_
  exact Eval.binary (x := n) (y := 0) (h.read count "565:16")
    (Eval.cast Eval.lit (by decide) rfl) rfl rfl rfl rfl

theorem full (link : Header.Linked library p) (h : Receiver m a b ringName)
    (count : Word m b sizeId n) (limit : Word m b capacityId cap) :
    Observation p m a fullName (boolean ((n : Int) == (cap : Int))) := by
  refine observe h rfl (Source.full_def link) ?_
  exact Eval.binary (x := n) (y := cap) (h.read count "570:16") (h.read limit "570:26")
    rfl rfl rfl rfl

end Theseus.Library.Ring
