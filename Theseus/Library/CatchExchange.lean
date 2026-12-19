import Theseus.Library.Catch
import Theseus.Logic.Transfer

/-! Update the protected part of the store and grant ownership of a
fresh exception in a single frame-preserving update. The exception
need not occupy the final block after unwinding has run destructors. -/
noncomputable section
namespace Theseus.Library.Catch
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def errorBatch (j : Nat) (code : Int) : Batch :=
  [(ownerKey j,.owner .exception .int 1),(cellKey ⟨j,0⟩,.cell 0 .int .live (.num code))]

variable {j : Nat} {code : Int} {k : Key} {e : Entry} {m out : Memory} {γ : GName}
  {xs ys : Batch} {W : Nat → Prop}

theorem errorBatch.member (mem : k ∈ (errorBatch j code).map Prod.fst) : k.1 = j := by
  simp only [errorBatch,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> rfl

theorem errorBatch.valid (nz : j ≠ 0) (rt : out.constantFloor = none)
    (error : out.blocks[j]? = some (some (Dynamic.Rollback.errorBlock code)))
    (mem : (k,e) ∈ errorBatch j code) : Valid out k e := by
  simp only [errorBatch,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .allocation (b := Dynamic.Rollback.errorBlock code) ⟨nz,error,rfl,rfl,rfl⟩
  · exact .element (b := Dynamic.Rollback.errorBlock code)
      ⟨nz,error,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩

theorem exchange (cover : Covers m xs W) (valid : ∀ k e, (k,e) ∈ ys → Valid out k e)
    (unique : (ys.map Prod.fst).Nodup) (owned : ∀ k ∈ ys.map Prod.fst, W k.1)
    (keep : ∀ i, i < m.blocks.size → ¬W i → out.blocks[i]? = m.blocks[i]?)
    (fresh : m.blocks.size ≤ j) (nz : j ≠ 0) (away : ¬W j) (rt : out.constantFloor = none)
    (error : out.blocks[j]? = some (some (Dynamic.Rollback.errorBlock code))) :
    heap γ m ∗ tickets γ xs ⊢ |==> (heap γ out ∗ tickets γ ys ∗ rights γ j code) := by
  have all : ((ys ++ errorBatch j code).map Prod.fst).Nodup := by
    rw [List.map_append,List.nodup_append]
    refine ⟨unique,by simp [errorBatch,ownerKey,cellKey],?_⟩
    rintro a ha b hb rfl
    exact away (errorBatch.member hb ▸ owned a ha)
  have step := heap.exchange (γ := γ) cover all
    (fun k e mem => (List.mem_append.mp mem).elim (valid k e) (errorBatch.valid nz rt error))
    (by
      intro k mem
      rw [List.map_append,List.mem_append] at mem
      exact mem.imp (owned k) (fun hit => (errorBatch.member hit).symm ▸ fresh)) keep rt
  rw [show rights γ j code = tickets γ (errorBatch j code) from rfl]
  iintro H
  imod step $$ H with ⟨H,T⟩
  imodintro
  ihave ⟨A,E⟩ := (tickets.append _ _).1 $$ T
  iframe

end Theseus.Library.Catch
