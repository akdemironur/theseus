import Theseus.Library.Unique.UseMove

/-! The normal-return pattern works for any representable initializer
and independent variable names. -/
namespace Theseus.Library.Unique.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem first {p : Program} {V : View} {x : Int} {f : File} (spec : Spec p V)
    (entry : EntryA p f x) (distinct : f.a ≠ f.b) (fits : Fits x) : Complete p x := by
  intro γ post finish
  unfold EntryA Entry at entry
  rw [entry]
  apply To.wp Arguments.block
  let m : Memory := ({} : Memory).enter
  have c : Context V [{}] m [] := Context.start V rfl
  have tr : initialWorld γ (.live [] [] {}) ⊢ heap γ m ∗ V.items γ [] := by
    change iprop(world γ {} ⊢ heap γ m ∗ V.items γ [])
    have keep : heap γ {} ⊢ heap γ m := heap.transport (fun _ _ h => h) rfl
    rw [View.items]
    iintro W
    ihave W := of_scalar.trans keep $$ W
    iframe
  refine tr.trans ?_
  change Goal p V γ m [] ((f.bodyA x).map Instr.exec ++ normal) post
  simp only [File.bodyA,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  refine make spec c fits (by decide) ?_
  intro m₁ a j ha c₁ size₁
  have init : m.blocks.size = 1 := rfl
  rw [← ha]
  refine move spec c₁ (by rw [ha]; exact distinct) (fun _ _ => rfl) (by omega) ?_
  intro m₂ b hb c₂ size₂
  have ne : a.id ≠ b.id := by rw [ha,hb]; exact distinct
  have bound := lookup (d := a) c₂ (by
    simp [lexical,List.lookup,beq_eq_false_iff_ne.mpr ne])
  rw [← hb]
  refine check spec c₂ bound (List.Perm.swap _ _ _) (fun _ _ => rfl) (by omega) ?_
  intro m₃ c₃ size₃
  exact read_return finish spec c₃ (lookup c₃ (by simp [lexical]))
    (by simp only [List.length_cons,List.length_nil]; omega)

end Theseus.Library.Unique.Caller
