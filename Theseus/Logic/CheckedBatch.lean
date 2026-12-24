import Theseus.Logic.Batch

/-! Kernel-checkable issuance from an empty heap at a concrete memory.
The certificate validates ownership and numeric or pointer cell facts.
It makes no claim that the memory is reachable. Supply a separate
execution proof for that. -/
namespace Theseus.Logic.Indexed
open Iris Iris.BI

abbrev Evidence (P : Prop) := { _unit : Unit // P }

private def scalarEq : (v w : Value) → Option (Evidence (v = w))
  | .num x,.num y => if eq : x = y then some ⟨(),congrArg Value.num eq⟩ else none
  | .ptr x,.ptr y => if eq : x = y then some ⟨(),congrArg Value.ptr eq⟩ else none
  | _,_ => none

private def shape : (ty : Ty) → (v : Value) → Option (Evidence (Shape ty v))
  | .uchar,.num _ | .int,.num _ | .uint,.num _ | .ulong,.num _ | .long,.num _ | .bool,.num _
  | .ptr _,.ptr _ => some ⟨(),trivial⟩
  | _,_ => none

def checkEntry (m : Memory) : (k : Key) → (e : Entry) → Option (Evidence (Valid m k e))
  | (j,0),.owner kind ty n => do
    match h : m.blocks[j]? with
    | some (some b) =>
      if proof : j ≠ 0 ∧ b.storage = kind ∧ b.ty = some ty ∧ b.size = n then
        return ⟨(),.allocation (j := j) (b := b)
          ⟨proof.1,h,proof.2.1,proof.2.2.1,proof.2.2.2⟩⟩
      else none
    | _ => none
  | (j,i+1),.cell gen ty phase v => do
    match h : m.blocks[j]? with
    | some (some b) =>
      if proof : j ≠ 0 ∧ i < b.size ∧ b.ty = some ty ∧ b.generation = gen ∧
          Memory.cellPhase b i = phase ∧ m.constantFloor = none then
        let read ← scalarEq (b.cells.getD i b.fill) v
        let typed ← shape ty v
        return ⟨(),.element (a := ⟨j,i⟩) (b := b) ⟨proof.1,h,proof.2.1,proof.2.2.1,
          proof.2.2.2.1,proof.2.2.2.2.1,read.property,typed.property,proof.2.2.2.2.2⟩⟩
      else none
    | _ => none
  | _,_ => none

def checkBatch (m : Memory) : (xs : Batch) →
    Option (Evidence (∀ k e, (k,e) ∈ xs → Valid m k e))
  | [] => some ⟨(),by simp⟩
  | (k,e) :: xs => do
    let first ← checkEntry m k e
    let tail ← checkBatch m xs
    return ⟨(),by
      intro j entry mem
      rcases List.mem_cons.mp mem with eq|rest
      · cases eq; exact first.property
      · exact tail.property j entry rest⟩

theorem absent_empty (k : Key) (e : Entry) (h : Valid {} k e) : False := by
  obtain ⟨b,hb⟩ := h.present
  change (#[none] : Array (Option Block))[k.1]? = some (some b) at hb
  have bound := (Array.getElem?_eq_some_iff.mp hb).choose
  change k.1 < 1 at bound
  rw [show k.1 = 0 by omega] at hb
  cases hb

local bi (IProp CppGF)

theorem issue_checked {γ : GName} {m : Memory} {xs : Batch}
    (unique : (xs.map Prod.fst).Nodup) (success : (checkBatch m xs).isSome) :
    heap γ {} ⊢ |==> (heap γ m ∗ tickets γ xs) :=
  Batch.issue unique ((checkBatch m xs).get success).property
    (fun k e h => (absent_empty k e h).elim) (fun k e h => (absent_empty k e h).elim)

end Theseus.Logic.Indexed
