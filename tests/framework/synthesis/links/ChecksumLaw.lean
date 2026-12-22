import Theseus.Library.IntList.Effects

/-! Isolate the obligations used to identify the exact returned store.
The body must restore scopes, account for every retired local, and
preserve every old block away from the receiver. The representation
determines the remaining blocks, including the payload of each node. -/
namespace Theseus.Tests.SumProof
open Logic Logic.Indexed Library Library.IntList

structure Residual (m out : Memory) (s : Site) (xs : List Node) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size + (3+xs.length)
  retired : ∀ j, m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none
  same : ∀ j, j < m.blocks.size → ¬footprint s xs j → out.blocks[j]? = m.blocks[j]?

variable {m out other : Memory} {s : Site} {xs : List Node} {j : Nat}

theorem outside (change : Changes m out (3+xs.length) (footprint s xs)) :
    Residual m out s xs :=
  ⟨change.scopes,change.size,change.retired,change.same⟩

theorem chainEq (a : Chain out xs) (b : Chain other xs) (hit : inside xs j) :
    out.blocks[j]? = other.blocks[j]? := by
  induction a with
  | nil => exact (inside_nil hit).elim
  | @cons node xs seen _ ih =>
    cases b with
    | cons seen' rest =>
      rcases inside_cons.mp hit with own|inner
      · have pos : j = node.root ∨ j = node.data.block ∨ j = node.next.block := by
          simp only [Node.owns,Node.data,Node.next] at *
          omega
        rcases pos with rfl|rfl|rfl
        · exact seen.header.trans seen'.header.symm
        · exact seen.data.present.trans seen'.data.present.symm
        · exact seen.next.present.trans seen'.next.present.symm
      · exact ih rest inner

theorem memoryEq (a : Ready out s xs.reverse) (b : Ready other s xs.reverse)
    (left : Residual m out s xs) (right : Residual m other s xs) : out = other := by
  have scopes := left.scopes.trans right.scopes.symm
  have size := left.size.trans right.size.symm
  have blocks : out.blocks = other.blocks := by
    apply Array.ext_getElem?
    intro i
    by_cases hit : footprint s xs i
    · rcases hit with own|node
      · have pos : i = s.root ∨ i = s.field.block := by
          simp only [Site.owns,Site.field] at *
          omega
        rcases pos with rfl|rfl
        · exact a.header.trans b.header.symm
        · exact a.field.present.trans b.field.present.symm
      · exact chainEq a.chain b.chain (inside_reverse.mpr node)
    by_cases old : i < m.blocks.size
    · exact (left.same i old hit).trans (right.same i old hit).symm
    by_cases lt : i < out.blocks.size
    · exact (left.retired i (by omega) lt).trans (right.retired i (by omega) (by omega)).symm
    rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by omega)]
  cases out
  cases other
  congr

def endpoint (m : Memory) (s : Site) (xs : List Node) :=
  Method.padded (stitch m s xs []) (3+xs.length)

theorem ready (h : Ready m s xs) : Ready (endpoint m s xs) s xs.reverse := by
  have present := h.turn.ready
  rw [List.append_nil] at present
  exact present.pad _

def FrameLaw := ∀ {m out : Memory} {s : Site} {xs : List Node},
  Ready m s xs → Ready out s xs.reverse → Residual m out s xs →
  Changes m out (3+xs.length) (footprint s xs)

theorem manualFrame : FrameLaw := by
  intro m out s xs h full residual
  have effect := h.turn.writes
  rw [List.append_nil] at effect
  have paid := effect.trans (Changes.holes _ (3+xs.length) _)
  rw [Nat.zero_add] at paid
  rw [memoryEq full (ready h) residual (outside paid)]
  exact paid

end Theseus.Tests.SumProof
