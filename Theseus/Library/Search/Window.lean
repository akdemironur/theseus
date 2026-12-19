import Theseus.Library.Search.Public
import Theseus.Library.Direct
import Theseus.Logic.IteratorRules

/-! The immutable observations in one search. Only the cells from the
current position through the search endpoint are needed. Other caller
cells need no value hypotheses. -/
namespace Theseus.Library.Search
open Logic Logic.Indexed Logic.Iter

structure Window (d : Template) where
  owner : Owner
  range : Addr
  first : Nat
  last : Nat
  key : Int
  scalar : owner.ty = d.elem
  capacity : owner.size = d.capacity
  small : d.capacity < 2^32
  bounds : first ≤ last ∧ last ≤ owner.size
  fits : d.kind.fits key

variable {d : Template}

def Window.pos (w : Window d) (i : Nat) : Position := ⟨w.owner,i⟩
def Window.base (w : Window d) := w.owner.addr 0

def MemberAt (m : Memory) (b : Block) (id : String) (t : Ty) (v : Int) : Prop :=
  ∃ f a c g, b.fields.find? (·.id == id) = some f ∧ f.binding = some a ∧
    Slot m a c g t .live (.num v)

structure Inputs (w : Window d) (m : Memory) : Prop where
  data : Live m w.owner
  direct : ∃ b, m.blocks[w.owner.block]? = some (some b) ∧ b.arraySite = none
  record : ∃ b, Method.Direct m w.range b d.rangeName ∧ b.phase = .live ∧
    MemberAt m b d.firstField .uint w.first ∧ MemberAt m b d.lastField .uint w.last ∧
    MemberAt m b d.keyField d.elem w.key

structure Suffix (w : Window d) (m : Memory) (i : Nat) (xs : List Int) : Prop extends Inputs w m where
  length : i + xs.length = w.last
  cells : ∀ j x, xs[j]? = some x →
    ∃ b, Slot m (w.owner.addr (i+j)) b w.owner.generation d.elem .live (.num x)

variable {w : Window d} {m out : Memory} {i j : Nat} {xs : List Int} {x : Int}
    {id : String} {t : Ty} {b : Block}

theorem MemberAt.transport (h : MemberAt m b id t x)
    (prior : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : MemberAt out b id t x := by
  obtain ⟨f,a,c,g,found,name,slot⟩ := h
  exact ⟨f,a,c,g,found,name,slot.transport
    (prior _ (Array.getElem?_eq_some_iff.mp slot.present).choose) rt⟩

theorem Inputs.transport (h : Inputs w m)
    (prior : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : Inputs w out := by
  obtain ⟨b,hb,direct⟩ := h.direct
  obtain ⟨z,record,live,first,last,key⟩ := h.record
  exact ⟨h.data.transport (prior _ h.data.bound) rt,⟨b,(prior _ h.data.bound).trans hb,direct⟩,
    z,record.transport (prior _ (Array.getElem?_eq_some_iff.mp record.present).choose) rt,
    live,first.transport prior rt,last.transport prior rt,key.transport prior rt⟩

theorem Inputs.element (h : Inputs w m) :
    ∃ b, m.element w.base = .ok b ∧ b.arraySite = none := by
  obtain ⟨b,hb,direct⟩ := h.direct
  obtain ⟨c,hc,_,_,sz,_⟩ := h.data.storage
  cases Option.some.inj (Option.some.inj (hb.symm.trans hc))
  refine ⟨_,?_,direct⟩
  simp [Window.base,Owner.addr,Memory.element,Memory.storageAt,h.data.nz,hb,sz,h.data.positive]

theorem Inputs.address (h : Inputs w m) :
    m.address (.loc w.base) = .ok (.ptr w.base) := by
  obtain ⟨_,el,direct⟩ := h.element
  simp [Memory.address,el,direct,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem Suffix.transport (h : Suffix w m i xs)
    (prior : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : Suffix w out i xs :=
  ⟨h.toInputs.transport prior rt,h.length,fun j y hj =>
    ⟨_,(h.cells j y hj).choose_spec.transport (prior _ h.data.bound) rt⟩⟩

theorem Suffix.span (h : Suffix w m i xs) :
    Span m (w.pos i) (w.pos w.last) :=
  h.data.span (by have := h.length; omega) w.bounds.2

theorem Suffix.more (h : Suffix w m i (x::xs)) : i < w.last := by
  have eq := h.length
  rw [List.length_cons] at eq
  omega

theorem Suffix.head (h : Suffix w m i (x::xs)) :
    ∃ b, Slot m (w.owner.addr i) b w.owner.generation d.elem .live (.num x) :=
  h.cells 0 x rfl

theorem Suffix.advance (h : Suffix w m i (x::xs)) : Suffix w m (i+1) xs := by
  refine ⟨h.toInputs,?_,?_⟩
  · have eq := h.length
    rw [List.length_cons] at eq
    omega
  · intro j y hj
    rw [show i+1+j = i+(j+1) by omega]
    exact h.cells (j+1) y hj

end Theseus.Library.Search
