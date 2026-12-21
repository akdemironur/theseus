import Theseus.Framework.AlgorithmCount
import Theseus.Library.Direct
import Theseus.Library.Padding
import Theseus.Logic.IteratorRules

/-! A range borrows initialized scalar cells. Each endpoint comprises the
location passed by reference and the mutable pointer location. In the raw
case these coincide. An object cursor additionally needs a live record and
an actual field binding to its pointer. -/
namespace Theseus.Framework.Algorithm.Count
open Library Logic Logic.Iter Logic.Indexed

structure Cursor where
  loc : Addr
  field : Addr
  generation : Nat

structure Range (d : Dict) where
  owner : Owner
  first : Nat
  last : Nat
  key : Int
  it : Cursor
  stop : Cursor
  ty : owner.ty = d.elem
  endBound : last ≤ owner.size
  fits : d.kind.fits key
  separate : it.field.block ≠ stop.field.block
  disjoint : it.field.block ≠ owner.block

variable {d : Dict} {w : Range d} {s : Cursor} {m out : Memory} {i : Nat}
  {xs : List Int} {x : Int} {b c : Block}

def Range.pos (w : Range d) (i : Nat) : Position := ⟨w.owner,i⟩

structure ObjectAt (d : Dict) (m : Memory) (s : Cursor) (b : Block) : Prop where
  direct : Method.Direct m s.loc b d.cls
  live : b.phase = .live
  field : ∃ f, b.fields.find? (·.id == d.field) = some f ∧ f.binding = some s.field

structure Attached (d : Dict) (m : Memory) (s : Cursor) : Prop where
  raw : d.mode = .raw → s.loc = s.field
  object : d.mode = .object → ∃ b, ObjectAt d m s b

theorem Attached.transport (h : Attached d m s)
    (same : s.loc.block < m.blocks.size → out.blocks[s.loc.block]? = m.blocks[s.loc.block]?)
    (rt : out.constantFloor = none) : Attached d out s := by
  refine ⟨h.raw,fun mode => ?_⟩
  obtain ⟨b,obj⟩ := h.object mode
  exact ⟨b,obj.direct.transport (same (Array.getElem?_eq_some_iff.mp obj.direct.present).choose)
    rt,obj.live,obj.field⟩

theorem Attached.keep {a : Addr} {g : Nat} {v : Value} (h : Attached d m s)
    (slot : Slot m a c g d.ptr .live v) (z : Value) :
    Attached d (put m a c z) s := by
  refine ⟨h.raw,fun mode => ?_⟩
  obtain ⟨b,obj⟩ := h.object mode
  have ne : a.block ≠ s.loc.block := by
    intro eq
    have hb := slot.present
    rw [eq,obj.direct.present] at hb
    cases Option.some.inj (Option.some.inj hb)
    have ty := slot.ty
    rw [obj.direct.ty] at ty
    cases ty
  exact ⟨b,obj.direct.transport (by simp [put,ne]) slot.runtime,obj.live,obj.field⟩

theorem Attached.element {v : Value} (h : Attached d m s)
    (slot : Slot m s.field c s.generation d.ptr .live v) :
    ∃ b, m.element s.loc = .ok b := by
  cases mode : d.mode with
  | raw => rw [h.raw mode]; exact ⟨_,slot.element⟩
  | object => exact ⟨_,(h.object mode).choose_spec.direct.element⟩

structure Ready (w : Range d) (m : Memory) (i : Nat) (c : Block) : Prop where
  span : Span m (w.pos i) (w.pos w.last)
  left : Attached d m w.it
  right : Attached d m w.stop
  pointer : Slot m w.it.field c w.it.generation d.ptr .live (.ptr (w.owner.addr i))
  endSlot : ∃ b, Slot m w.stop.field b w.stop.generation d.ptr .live (.ptr (w.owner.addr w.last))

structure Suffix (w : Range d) (m : Memory) (i : Nat) (xs : List Int) (c : Block) : Prop
    extends Ready w m i c where
  length : i + xs.length = w.last
  cells : ∀ j x, xs[j]? = some x →
    ∃ b, Slot m (w.owner.addr (i+j)) b w.owner.generation d.elem .live (.num x)

def moved (w : Range d) (m : Memory) (i : Nat) (c : Block) :=
  put m w.it.field c (.ptr (w.owner.addr (i+1)))
def advanced (w : Range d) (i : Nat) (c : Block) :=
  {c with cells := c.cells.insert w.it.field.index (.ptr (w.owner.addr (i+1)))}

theorem Ready.transport (h : Ready w m i c)
    (prior : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : Ready w out i c := by
  obtain ⟨z,slot⟩ := h.endSlot
  have live := h.span.firstValid.live
  exact ⟨(live.transport (prior _ live.bound) rt).span h.span.ordered w.endBound,
    h.left.transport (prior _) rt,h.right.transport (prior _) rt,
    h.pointer.transport (prior _ (Array.getElem?_eq_some_iff.mp h.pointer.present).choose) rt,
    z,slot.transport (prior _ (Array.getElem?_eq_some_iff.mp slot.present).choose) rt⟩

theorem Ready.enter (h : Ready w m i c) : Ready w m.enter i c :=
  h.transport (fun _ _ => rfl) h.pointer.runtime

theorem Ready.effect (h : Ready w m i c) :
    Changes m (moved w m i c) 0 (· = w.it.field.block) :=
  Changes.write h.pointer _ rfl

theorem Ready.step (h : Ready w m i c) (lt : i < w.last) :
    Ready w (moved w m i c) (i+1) (advanced w i c) := by
  obtain ⟨z,slot⟩ := h.endSlot
  exact ⟨(h.span.advance lt).preserve h.effect,h.left.keep h.pointer _,h.right.keep h.pointer _,
    h.pointer.after trivial,z,slot.transport (by simp [moved,put,w.separate]) h.pointer.runtime⟩

theorem Suffix.head (h : Suffix w m i (x::xs) c) :
    ∃ b, Slot m (w.owner.addr i) b w.owner.generation d.elem .live (.num x) :=
  h.cells 0 x rfl

theorem Suffix.more (h : Suffix w m i (x::xs) c) : i < w.last := by
  have len := h.length
  rw [List.length_cons] at len
  omega

theorem Suffix.step (h : Suffix w m i (x::xs) c) :
    Suffix w (moved w m i c) (i+1) xs (advanced w i c) := by
  have len := h.length
  rw [List.length_cons] at len
  refine ⟨h.toReady.step h.more,by omega,?_⟩
  intro j z idx
  rw [show i+1+j = i+(j+1) by omega]
  obtain ⟨b,slot⟩ := h.cells (j+1) z idx
  exact ⟨b,slot.transport (by simp [moved,put,Owner.addr,w.disjoint]) h.pointer.runtime⟩

/-- Programs may call the operations under *any* ordinary continuation.
No concrete procedure invocation, successful count or entire loop path
is supplied by the provider. -/
structure Bound (w : Range d) (m : Memory) : Prop where
  it : m.lookup d.it = .ok (.loc w.it.loc)
  stop : m.lookup d.stop = .ok (.loc w.stop.loc)

structure Operations (p : Program) (d : Dict) : Prop where
  more : ∀ {w : Range d} {m i c}, Ready w m i c → Bound w m →
    m.blocks.size + d.mode.extra 1 ≤ 2^31 →
    d.testHole.Run p m (boolean (i != w.last)) (Method.padded m (d.mode.extra 1))
  current : ∀ {w : Range d} {m i c}, Ready w m i c → Bound w m → i < w.last →
    m.blocks.size + d.mode.extra 1 ≤ 2^31 →
    d.accessHole.Run p m (.loc (w.owner.addr i)) (Method.padded m (d.mode.extra 1))
  advance : ∀ {w : Range d} {m i c}, Ready w m i c → Bound w m → i < w.last →
    m.blocks.size + d.mode.extra 1 ≤ 2^31 →
    d.advanceHole.Run p m (.loc w.it.loc) (Method.padded (moved w m i c) (d.mode.extra 1))

end Theseus.Framework.Algorithm.Count
