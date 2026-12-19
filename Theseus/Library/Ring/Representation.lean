import Theseus.Library.Ring.Access

/-! Abstract ring views hide the physical buffer. The concrete view
borrows all initialized elements. Its six owner tickets cover the
automatic class, four scalar subobjects and empty popper, leaving
backing allocation ownership with the caller. -/
noncomputable section
namespace Theseus.Library.Ring
open Logic Logic.Indexed Circular Iris Iris.BI
local bi (IProp CppGF)

def Site.outside (s : Site) (d : Addr) : Prop :=
  d.block ≠ s.base.block ∧ d.block ≠ s.loc.block ∧ d.block ≠ s.data.block ∧
  d.block ≠ s.front.block ∧ d.block ≠ s.used.block ∧ d.block ≠ s.limit.block ∧
  d.block ≠ s.popper.block

structure View where
  live : Site → Nat → Memory → Prop
  own : Site → Nat → GName → List Int → Assertion
  address : ∀ {s n m}, live s n m → m.address (.loc s.loc) = .ok (.ptr s.loc)
  range : ∀ {s n m}, live s n m → Range m s.base n
  capacity : ∀ {s n m}, live s n m → 0 < n ∧ n ≤ 2^32
  extend : ∀ {s n m out}, live s n m →
    (∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) →
    out.constantFloor = none → live s n out

structure Live (s : Site) (n : Nat) (m : Memory) : Prop where
  layout : ∃ b c, Layout s m b ∧ Counts.binding b popperId s.popper ∧
    Receiver m s.popper c popperName ∧ c.arraySite = none
  range : Range m s.base n
  capacity : 0 < n ∧ n ≤ 2^32

def storage (s : Site) (γ : GName) := iprop(
  owner γ s.loc.block .auto (.record ringName) 1 ∗
  owner γ s.data.block .member (.ptr .int) 1 ∗
  owner γ s.front.block .member .ulong 1 ∗
  owner γ s.used.block .member .ulong 1 ∗
  owner γ s.limit.block .member .ulong 1 ∗
  owner γ s.popper.block .member (.record popperName) 1)

def fields (s : Site) (γ : GName) (q : Buffer Int) := iprop(
  cell γ s.data s.dataGen (.ptr .int) .live (.ptr s.base) ∗
  s.toIndices.own γ q.head q.count q.capacity)

def ownBuffer (s : Site) (γ : GName) (q : Buffer Int) := iprop(
  fields s γ q ∗ slice γ s.base s.gen q.cells ∗ storage s γ)

def representation (s : Site) (n : Nat) (γ : GName) (xs : List Int) := iprop(
  ∃ q : Buffer Int, ⌜Represents q n xs⌝ ∗ ownBuffer s γ q)

variable {p : Program} {s : Site} {q : Buffer Int} {m out : Memory} {γ : GName}
  {n d : Nat} {xs : List Int} {W : Nat → Prop}

theorem Live.address (l : Live s n m) : m.address (.loc s.loc) = .ok (.ptr s.loc) := by
  obtain ⟨b,_,h,_⟩ := l.layout
  exact Counts.address (s := s.toCounts) ⟨b,h.toLayout⟩

theorem Live.extend (l : Live s n m)
    (keep : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : Live s n out := by
  obtain ⟨b,c,h,hf,pop,direct⟩ := l.layout
  obtain ⟨z,hz,facts⟩ := l.range.allocated
  have r := h.receiver
  have site : Receiver out s.loc b ringName :=
    {r with runtime := rt, present := (keep _ (Array.getElem?_eq_some_iff.mp r.present).choose).trans r.present}
  have old := (keep _ (Array.getElem?_eq_some_iff.mp pop.present).choose).trans pop.present
  exact ⟨⟨b,c,⟨⟨site,h.self,h.used,h.limit⟩,h.front,h.data⟩,hf,
    {pop with runtime := rt, present := old},direct⟩,
    ⟨l.range.nz,⟨z,(keep _ (Array.getElem?_eq_some_iff.mp hz).choose).trans hz,facts⟩,rt⟩,
    l.capacity⟩

theorem Live.stable (l : Live s n m) (step : Changes m out d W) : Live s n out := by
  obtain ⟨b,c,h,hf,pop,direct⟩ := l.layout
  have r := h.receiver
  obtain ⟨cells,hb⟩ := step.shape _ _ r.present
  obtain ⟨popCells,hc⟩ := step.shape _ _ pop.present
  have site : Receiver out s.loc {b with cells} ringName :=
    {r with present := hb, runtime := step.runtime r.runtime}
  exact ⟨⟨{b with cells},{c with cells := popCells},⟨⟨site,h.self,h.used,h.limit⟩,h.front,h.data⟩,
    hf,{pop with present := hc,runtime := step.runtime pop.runtime},direct⟩,
    step.range l.range,l.capacity⟩

def concrete : View := ⟨Live,representation,Live.address,Live.range,Live.capacity,Live.extend⟩

theorem ready (l : Live s n m) (rep : Represents q n xs) :
    heap γ m ∗ fields s γ q ⊢ ⌜∃ b c u, Ready s m q b c u⌝ := by
  obtain ⟨b,_,layout,_⟩ := l.layout
  unfold fields
  iintro ⟨H,D,N⟩
  ihave %data := Indexed.agreement $$ [$H $D]
  ihave %slots := Indices.read $$ [$H $N]
  obtain ⟨⟨c,index⟩,⟨u,size⟩,cap⟩ := slots
  ipureintro
  exact ⟨b,c,u,layout,index,size,cap,data,rep.capacity.symm ▸ l.range⟩

theorem expose {P : Assertion} {Q : Ensures} {state : State} {k : Code} {vs : Stack}
    (live : Live s n m)
    (proof : ∀ {q b c u}, Represents q n xs → Ready s m q b c u →
      Rule γ p state m iprop(ownBuffer s γ q ∗ P) k vs Q) :
    Rule γ p state m iprop(representation s n γ xs ∗ P) k vs Q := by
  intro hist post F next
  unfold representation ownBuffer
  iintro ⟨W,⟨⟨%q,%rep,A,B,C⟩,X⟩,R⟩
  ihave %found := ready live rep $$ [$W $A]
  obtain ⟨b,c,u,r⟩ := found
  iapply proof rep r hist post F next
  unfold ownBuffer
  iframe

theorem heap_padded (runtime : m.constantFloor = none) (count : Nat) :
    heap γ m ⊢ heap γ (Method.padded m count) := by
  refine heap.transport ?_ runtime
  intro j b hb
  exact (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose count).trans hb

end Theseus.Library.Ring
