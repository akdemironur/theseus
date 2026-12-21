import AuxiliaryCases
import InvariantList

/-! The checksum caller wants two separately accessible portions of the
rewritten next cells. Keep the terminal exclusion needed for reassembly.
Replay the discovered specialization on the arbitrary middle address. -/
noncomputable section
namespace Theseus.Tests.AuxiliaryChecksum
open Framework.Segments Logic Logic.Indexed Library Library.IntList ChainView AuxiliaryCases
open Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {s : Site} {xs ys : List Node} {m : Memory} {a b : Addr}

theorem replay (γ : GName) (xs : List Node) (b : Addr) :
    tickets γ (relink shape b [] xs) = tickets γ (shape.rows xs.reverse b) := by
  cpp_aux_replay 3

def piece (γ : GName) (a : Addr) (xs : List Node) (b : Addr) :=
  iprop(⌜a = shape.front xs.reverse b ∧ shape.clear xs.reverse b⌝ ∗
    tickets γ (relink shape b [] xs))

theorem exactPiece :
    piece γ a xs b = shape.segment γ a xs.reverse b := by
  rw [piece,Shape.segment,replay,shape.tickets_eq]

theorem base : piece γ a [] b ⊣⊢ ⌜a = b⌝ := by
  rw [exactPiece,List.reverse_nil]
  exact shape.empty

/-- The split on two source intervals swaps their order and recomputes
the intermediate endpoint. The reverse implication checks the cut. -/
theorem divide :
    piece γ a (xs ++ ys) b =
      iprop(⌜shape.clear ys.reverse b⌝ ∗ piece γ a ys (shape.front xs.reverse b) ∗
        piece γ (shape.front xs.reverse b) xs b) := by
  rw [exactPiece,exactPiece,exactPiece,List.reverse_append]
  apply BIBase.BiEntails.to_eq
  constructor
  · exact shape.split
  · iintro ⟨%clear,H⟩
    iapply shape.append clear $$ H

theorem step (x : Node) :
    piece γ a (x::xs) b = iprop(⌜shape.clear xs.reverse b⌝ ∗
      piece γ a xs x.loc ∗ piece γ x.loc [x] b) :=
  divide (xs := [x]) (ys := xs)

theorem support :
    heap γ m ∗ piece γ a xs b ⊢
      ⌜(xs.map Node.loc).Nodup ∧ ¬inside xs b.block ∧
        ∀ j, inside xs j → j ≠ 0 ∧ ∃ block, m.blocks[j]? = some (some block)⌝ := by
  rw [exactPiece,Shape.segment]
  iintro ⟨W,%endpoint,H⟩
  ihave %sep := shape.children $$ H
  ihave %ok := shape.current $$ [$W $H]
  ipureintro
  have ids : (xs.reverse.map Node.loc).Nodup := shape.identities sep
  rw [List.map_reverse,List.Nodup,List.pairwise_reverse] at ids
  exact ⟨ids.imp (fun diff => Ne.symm diff),
    fun bad => shape.excludes ok endpoint.2 (inside_reverse.mpr bad),
    fun _ mem => shape.present ok (inside_reverse.mpr mem)⟩

theorem sharedChild (x : Node) : piece γ a [x,x] b ⊢ ⌜False⌝ := by
  rw [exactPiece,Shape.segment]
  iintro ⟨-,H⟩
  ihave %sep := shape.children $$ H
  ipureintro
  have ids := shape.identities sep
  simp at ids

def splitResult (γ : GName) (s : Site) (xs ys : List Node) : Assertion :=
  let head := top (xs ++ ys).reverse
  let mid := top xs.reverse
  iprop(tickets γ (container s head) ∗ piece γ head ys mid ∗ piece γ mid xs .null)

theorem restore :
    splitResult γ s xs ys = representation γ s (xs ++ ys).reverse := by
  let head := top (xs ++ ys).reverse
  have whole : piece γ head (xs ++ ys) .null = chain γ (xs ++ ys).reverse := by
    rw [exactPiece,ChainView.closed,chain_eq]
  rw [divide,ChainView.first] at whole
  dsimp only [splitResult,representation]
  rw [← whole]
  apply BIBase.BiEntails.to_eq
  constructor
  · iintro ⟨C,H⟩
    iframe C H
    ipureintro; exact .inl rfl
  · iintro ⟨C,-,H⟩
    iframe C H

/-- The original same-address frame, charge, result, modes and node
identities remain available when the caller opens the two pieces. -/
theorem client {k : Code} {vs : Stack} (live : concrete.live m s (xs ++ ys))
    (bound : (xs ++ ys).length ≤ 65535)
    (room : m.blocks.size + (3+(xs ++ ys).length) ≤ 2^31) (phase : Object.Ordinary k) :
    Invocation γ RecurrenceSource.program RecurrenceCases.checksumDecl.key [.loc s.field]
      m (representation γ s (xs ++ ys)) k vs (fun ex out ev => iprop(
        ⌜ex = .value (.num (RecurrenceChecksum.answer (xs ++ ys))) ∧ ev = [] ∧
          Changes m out (3+(xs ++ ys).length) (footprint s (xs ++ ys)) ∧
          concrete.live out s (xs ++ ys).reverse⌝ ∗ splitResult γ s xs ys)) := by
  rw [restore]
  exact InvariantList.invocation γ live bound room phase

#print axioms client
#print axioms sharedChild
end Theseus.Tests.AuxiliaryChecksum
