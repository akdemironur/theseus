import Theseus.Library.Search.Operators
import Theseus.Logic.ObservedInvocation

/-! Public spatial cursor operations. The owner position and its pointer
ticket are separate from the borrow of the array cells. Const methods
return the identical ticket, even when the result is a reference. -/
noncomputable section
namespace Theseus.Library.Search.CursorSite
open Logic Logic.Indexed Logic.Iter Iris Iris.BI
local bi (IProp CppGF)

def attached (s : CursorSite) (d : Template) (m : Memory) : Prop :=
  ∃ b, Method.Direct m s.loc b d.cls ∧ b.phase = .live ∧
    ∃ f, b.fields.find? (·.id == d.posField) = some f ∧ f.binding = some s.field

def token (s : CursorSite) (d : Template) (γ : GName) (pos : Position) := iprop(
  ⌜pos.owner.ty = d.elem ∧ pos.owner.size = d.capacity⌝ ∗
  cell γ s.field s.generation d.ptr .live (.ptr pos.addr))

def holds (s : CursorSite) (d : Template) (m : Memory) (pos : Position) :=
  ∃ b c, CursorAt m d s pos b c

variable {p : Program} {m : Memory} {d : Template} {δ : Symbols}
  {s u : CursorSite} {pos stop : Position} {γ : GName} {k : Code} {vs : Stack}

theorem inspect (site : s.attached d m) :
    heap γ m ∗ s.token d γ pos ⊢ ⌜s.holds d m pos⌝ := by
  obtain ⟨b,object,live,binding⟩ := site
  unfold token
  iintro ⟨W,%typed,X⟩
  ihave %facts := Indexed.agreement $$ [$W $X]
  obtain ⟨c,cell⟩ := facts
  ipureintro
  exact ⟨b,c,object,live,binding,cell,typed.1,typed.2⟩

theorem read (checked : Matches p d δ) (site : s.attached d m)
    (span : Span m pos stop) (more : pos.index < stop.index)
    (phase : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31) :
    Invocation γ p d.opRead [.ptr s.loc] m (s.token d γ pos) k vs
      (retained m 1 (.loc pos.addr) [] (s.token d γ pos)) := by
  refine Invocation.observed span.firstValid.live.runtime (inspect site) ?_
  rintro i order stack ⟨_,_,atPos⟩ hd
  exact dereference checked atPos span more i order stack vs k hd phase room

def comparePost (s u : CursorSite) (d : Template) (γ : GName) (m : Memory)
    (pos stop : Position) (ne : Bool) :=
  retained m (if ne then 2 else 1) (boolean (if ne then pos.index != stop.index
    else pos.index == stop.index)) [] iprop(s.token d γ pos ∗ u.token d γ stop)

theorem compare (checked : Matches p d δ) (a : s.attached d m) (b : u.attached d m)
    (owner : pos.owner = stop.owner) (left : Iter.Valid m pos) (right : Iter.Valid m stop)
    (ne : Bool) (phase : Object.Ordinary k) (room : m.blocks.size + (if ne then 2 else 1) ≤ 2^31) :
    Invocation γ p (if ne then d.opNe else d.opEq) [.ptr s.loc,.loc u.loc] m
      iprop(s.token d γ pos ∗ u.token d γ stop) k vs (s.comparePost u d γ m pos stop ne) := by
  refine Invocation.observed (ready := s.holds d m pos ∧ u.holds d m stop)
    left.live.runtime ?_ ?_
  · iintro ⟨W,X,Y⟩
    ihave %l := inspect a $$ [$W $X]
    ihave %r := inspect b $$ [$W $Y]
    ipureintro
    exact ⟨l,r⟩
  · rintro i order stack ⟨⟨_,_,x⟩,⟨_,_,y⟩⟩ hd
    cases ne
    · exact equal checked x y owner left right i order stack vs k hd phase room
    · exact unequal checked x y owner left right hd phase room

theorem compare_self (checked : Matches p d δ) (site : s.attached d m)
    (valid : Iter.Valid m pos) (phase : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31) :
    Invocation γ p d.opEq [.ptr s.loc,.loc s.loc] m (s.token d γ pos) k vs
      (retained m 1 (boolean true) [] (s.token d γ pos)) := by
  refine Invocation.observed valid.live.runtime (inspect site) ?_
  rintro i order stack ⟨_,_,x⟩ hd
  have path := equal checked x x rfl valid valid i order stack vs k hd phase room
  simpa [Method.Arg.cost,Method.padded] using path

def advanced (s : CursorSite) (d : Template) (γ : GName) (m : Memory)
    (pos stop : Position) : Ensures :=
  fun e out word => iprop(⌜e = .value (.loc s.loc) ∧ word = [] ∧
    Changes m out 1 (· = s.field.block) ∧ s.attached d out ∧ Span out pos.next stop⌝ ∗
    s.token d γ pos.next)

theorem step (checked : Matches p d δ) (site : s.attached d m)
    (span : Span m pos stop) (more : pos.index < stop.index)
    (phase : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31) :
    Invocation γ p d.opInc [.ptr s.loc] m (s.token d γ pos) k vs
      (s.advanced d γ m pos stop) := by
  intro i order stack hd
  apply Rule.inspect (inspect site)
  rintro ⟨b,c,current⟩
  let mid := put m s.field c (.ptr pos.next.addr)
  let out := Method.padded mid 1
  have writes : Changes m out 1 (· = s.field.block) :=
    (Changes.write (W := fun j => j = s.field.block) current.pointer _ rfl).trans (Changes.holes mid 1 _)
  have next : s.holds d out pos.next := ⟨_,_,current.advance.pad⟩
  obtain ⟨_,_,ready⟩ := next
  refine Rule.lift (exit := .value (.loc s.loc)) (out := out)
    (increment checked current span more hd phase room) ?_
  dsimp only [advanced,token]
  iintro ⟨W,%typed,H⟩
  imod Indexed.write current.pointer (w := .ptr pos.next.addr) trivial $$ [$W $H] with ⟨W,H⟩
  imodintro
  iframe H
  isplitl [W]
  · iapply heap.transport _ ready.object.runtime $$ W
    intro j b hb
    exact (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose 1).trans hb
  isplit <;> ipureintro
  · exact ⟨rfl,rfl,writes,⟨_,ready.object,ready.live,ready.binding⟩,(span.advance more).preserve writes⟩
  · exact typed

end Theseus.Library.Search.CursorSite
