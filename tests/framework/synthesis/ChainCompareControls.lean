import ChainCompareRun

/-! The public split needs the intermediate link even when both
payloads coincide. A true theorem at null does not supply this law. -/
noncomputable section
namespace Theseus.Tests.ChainCompare
open Framework.Segments Logic Logic.Indexed Library.IntList ChainView AuxiliaryCases
open AuxiliaryChecksum (piece)
open Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {xs ys : List Node} {m : Memory} {a b : Addr}

theorem base (law : Law) : piece γ a [] b ⊣⊢ ⌜a = b⌝ := by
  rw [segment law,List.reverse_nil]
  exact shape.empty

theorem step (law : Law) (x : Node) :
    piece γ a (x::xs) b = iprop(⌜shape.clear xs.reverse b⌝ ∗
      piece γ a xs x.loc ∗ piece γ x.loc [x] b) :=
  divide (xs := [x]) (ys := xs) law

theorem support (law : Law) :
    heap γ m ∗ piece γ a xs b ⊢
      ⌜(xs.map Node.loc).Nodup ∧ ¬inside xs b.block ∧
        ∀ j, inside xs j → j ≠ 0 ∧ ∃ block, m.blocks[j]? = some (some block)⌝ := by
  rw [segment law,Shape.segment]
  iintro ⟨W,%endpoint,H⟩
  ihave %sep := shape.children $$ H
  ihave %ok := shape.current $$ [$W $H]
  ipureintro
  have ids : (xs.reverse.map Node.loc).Nodup := shape.identities sep
  rw [List.map_reverse,List.Nodup,List.pairwise_reverse] at ids
  exact ⟨ids.imp (fun diff => Ne.symm diff),
    fun bad => shape.excludes ok endpoint.2 (inside_reverse.mpr bad),
    fun _ mem => shape.present ok (inside_reverse.mpr mem)⟩

theorem repeatedChild (law : Law) (x : Node) : piece γ a [x,x] b ⊢ ⌜False⌝ := by
  rw [segment law,Shape.segment]
  iintro ⟨-,H⟩
  ihave %sep := shape.children $$ H
  ipureintro
  have ids := shape.identities sep
  simp at ids

theorem middle (γ : GName) :
    heap γ {} ⊢ |==> (heap γ pairStore ∗ tickets γ (relink shape two.loc [] [one])) :=
  issue_checked (by decide) rfl

theorem stale :
    ¬ shape.Current pairStore [one] .null ∧
    relink shape two.loc [] [one] ≠ shape.rows [one].reverse .null := by
  have bad : ¬ shape.Current pairStore [one] .null := by
    intro valid
    have pointer := shape.successor valid
    change (Except.ok (.ptr two.loc) : Except Fault Value) = .ok (.ptr .null) at pointer
    exact (by decide : two.loc ≠ .null) (Value.ptr.inj (Except.ok.inj pointer))
  refine ⟨bad,fun same => bad ?_⟩
  have ok : (checkBatch pairStore (relink shape two.loc [] [one])).isSome := rfl
  rw [same] at ok
  exact ((checkBatch _ _).get ok).property

theorem ordered :
    one.value = two.value ∧
    relink shape .null (node one .null) [two] ≠
      node one .null ++ shape.rows [two].reverse .null := by
  refine ⟨rfl,fun same => ?_⟩
  have key := congrArg (fun rs => rs.head?.map (fun r => r.1.1)) same
  change some 4 = some 1 at key
  contradiction

theorem strict (γ : GName) (xs _ys : List Node) (b : Addr) :
    tickets γ (relink shape b [] xs) = tickets γ (shape.rows xs.reverse b) := by
  fail_if_success cpp_aux_lookup
  fail_if_success cpp_aux_replay 2
  fail_if_success
    have staleAtCut : tickets γ (relink shape b [] xs) =
        tickets γ (shape.rows xs.reverse .null) := by cpp_aux_replay 3
  fail_if_success
    have sibling : relink shape b [] xs = shape.rows _ys.reverse b := by cpp_aux
  cpp_aux_replay 3

theorem rejectSpecialization (law : Law) : Checksum := by
  have onlyNull : ∀ γ xs, tickets γ (relink shape .null [] xs) =
      tickets γ (shape.rows xs.reverse .null) := fun γ xs => law γ xs .null
  intro γ s xs ys m k vs live bound room phase
  fail_if_success exact splitCall onlyNull live bound room phase
  exact splitCall law live bound room phase

#print axioms base
#print axioms step
#print axioms support
#print axioms repeatedChild
#print axioms middle
#print axioms stale
#print axioms ordered
#print axioms strict
#print axioms rejectSpecialization
end Theseus.Tests.ChainCompare
