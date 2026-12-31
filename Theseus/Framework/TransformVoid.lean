import Theseus.Framework.MutableBridge
import Theseus.Framework.MutableInfer

/-! Reuse the relational call rules for two-argument void transformations.
    The scalar placeholder must have no effect on the actual arguments. -/
noncomputable section
namespace Theseus.Framework.Buffer
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem arranged_length (xs : List Int) : (arranged xs).length = xs.length :=
  List.length_mergeSort xs

theorem Contract.relational {p : Program} {fn : String} {valid : List Int → Prop}
    {cost : Nat} {update : List Int → List Int} {layout : Scalar.Layout Int}
    (run : Buffer.Contract p fn valid (fun _ => cost) update)
    (args : ∀ a n k, (layout a n k).map Scalar.Arg.value = [.ptr a, .num n])
    (same : ∀ xs, valid xs → (update xs).length = xs.length) :
    Mutable.Contract p fn layout (fun xs _ => valid xs) cost
      (fun xs k ys v => Mutable.outside Mutable.allCells xs k ys ∧ v = .unit ∧ ys = update xs) := by
  intro γ m a g xs key info exprs reads range ok room k vs
  rw [args] at reads
  cases reads with | cons ptr rest =>
  cases rest with | cons len done =>
  cases done
  refine (run γ m a g xs info _ _ ptr len range ok room k vs).consequence .rfl ?_
  intro e out ev
  iintro ⟨%facts,H⟩
  obtain ⟨exit,events,fp⟩ := facts
  iapply exists_intro (update xs)
  iapply exists_intro Value.unit
  iframe H
  ipureintro
  refine ⟨exit,⟨?_,rfl,rfl⟩,.inl rfl,same xs ok,events,fp⟩
  exact fun _ _ denied => False.elim (denied trivial)

end Theseus.Framework.Buffer
