import Theseus.Behavior
import Std.Data.TreeMap.Lemmas

/-! A concrete caller for any integer list, including a zero-length
    slice of a live allocation. Equal values occupy distinct cells. -/
namespace Theseus.Framework.Buffer.Scalar.Witness

def base : Addr := ⟨1, 0⟩

def block (xs : List Int) : Block :=
  { storage := .auto, ty := some .int, size := max 1 xs.length, fill := .uninit
    cells := Std.TreeMap.ofList ((xs.map Value.num).zipIdx.map Prod.swap) }

def caller (xs : List Int) : Memory :=
  { blocks := #[none, some (block xs)], scopes := [{ owned := [1] }] }

theorem live (xs : List Int) :
    ∀ (j : Nat) (x : Int), xs[j]? = some x →
      ∃ b : Block, base.block ≠ 0 ∧ (caller xs).blocks[base.block]? = some (some b) ∧
        base.index + j < b.size ∧ b.ty = some .int ∧
        Memory.cellPhase b (base.index + j) = .live ∧
        b.cells.getD (base.index + j) b.fill = .num x ∧ b.elements = none := by
  intro j x h
  refine ⟨block xs, by decide, rfl, ?_, rfl, rfl, ?_, rfl⟩
  · simpa [base, block] using Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h).choose
      (Nat.le_max_right 1 xs.length)
  · simp only [base, Nat.zero_add, block]
    apply Std.TreeMap.getD_ofList_of_mem (k := j) (by simp)
    · have nd : ((xs.map Value.num).zipIdx.map Prod.snd).Nodup := by
        rw [List.zipIdx_map_snd]
        exact List.nodup_range' _
      rw [List.Nodup, List.pairwise_map] at nd
      simpa only [List.pairwise_map, Prod.fst_swap, Std.LawfulEqOrd.compare_eq_iff_eq] using nd
    · exact List.mem_map.mpr ⟨(.num x, j), List.mk_mem_zipIdx_iff_getElem?.mpr
        (by simp [h]), rfl⟩

end Theseus.Framework.Buffer.Scalar.Witness
