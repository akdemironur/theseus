import Utf8
import Proof

/-! A reversible change of proof interface for the actual scalar contract.
The split is logical. It is not an execution cut in a vector implementation.
The public Claim and the existing C++ translation are used without edits. -/
namespace Theseus.Interface.UTF8
open App Theseus Theseus.Logic

def ByChunks {O : Type} (p : Program) (view : List Nat → O) (d : O → List Nat → Bool) : Prop :=
  ∀ (xs ys : List Nat) (m : Memory) (base : Addr),
    ByteBuffer m base (xs ++ ys) →
    m.constantFloor = none →
    0 < m.blocks.size →
    m.blocks.size + 4 + 5 * (xs ++ ys).length ≤ 2 ^ 31 →
    ∀ (i : Info) (k : Code) (order : List Nat) (stack vs : Stack),
      gather order stack = ([.ptr base, .num (xs ++ ys).length], vs) →
      ∃ out, Preserves m out ∧
        To p (.live (.invoke i symbol order :: k) stack m)
          (.live k (boolean (d (view xs) ys) :: vs) out)

/-- Eliminate the output Boolean and all quiet execution steps from the
choice of *interface*. The memory witness remains outside the run quantifier. -/
theorem reexpress {O : Type} (p : Program) (view : List Nat → O) (d : O → List Nat → Bool)
    (grammar : ∀ xs ys, ValidUtf8 (xs ++ ys) ↔ d (view xs) ys = true) :
    App.Claim p ↔ ByChunks p view d := by
  constructor
  · intro h xs ys m base buf runtime lo room i k order stack vs args
    obtain ⟨b,out,right,kept,run⟩ := h (xs ++ ys) m base buf runtime lo room i k order stack vs args
    have eq : b = d (view xs) ys := Bool.eq_iff_iff.mpr (right.trans (grammar xs ys))
    rw [← eq]
    exact ⟨out,kept,complete run⟩
  · intro h bytes m base buf runtime lo room i k order stack vs args
    obtain ⟨out,kept,seg⟩ := h [] bytes m base buf runtime lo room i k order stack vs args
    exact ⟨d (view []) bytes,out,(grammar [] bytes).symm,kept,seg.sound⟩

theorem scalar : ByChunks App.program summary accepts :=
  (reexpress App.program summary accepts stream).mp App.result

theorem restored : App.Claim App.program :=
  (reexpress App.program summary accepts stream).mpr scalar

/-- A chunk can be processed independently for each incoming residual.
Composing the resulting functions does not inspect the bytes again. -/
def block (xs : List Nat) (q : Residual) := xs.foldl step q

theorem compose (xs ys : List Nat) : block (xs ++ ys) = block ys ∘ block xs := by
  funext q
  simp [block,List.foldl_append]

def combine (chunks : List (List Nat)) : Residual → Residual :=
  (chunks.map block).foldr (fun f g => g ∘ f) id

theorem combine_correct (chunks : List (List Nat)) : combine chunks = block chunks.flatten := by
  induction chunks with
  | nil => rfl
  | cons x xs ih =>
    change combine xs ∘ block x = block (x ++ xs.flatten)
    rw [ih,compose]

/-- Applies to every split, including an empty chunk and a split inside a
code point. This is a semantic block decomposition, not an intrinsic model. -/
theorem blocks (chunks : List (List Nat)) (ys : List Nat) :
    ValidUtf8 (chunks.flatten ++ ys) ↔ accepts (combine chunks .ready) ys = true := by
  rw [combine_correct]
  exact stream ..

#print axioms blocks
#print axioms reexpress
#print axioms scalar
#print axioms restored
end Theseus.Interface.UTF8
