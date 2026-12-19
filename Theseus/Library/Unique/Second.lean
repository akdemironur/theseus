import Theseus.Library.Unique.Unwind

/-! The caught result is the second adopted value. The first one is
disposed by move assignment and the last one by reset. Self-move is a
no-op. The third owner releases its asset during unwinding. -/
namespace Theseus.Library.Unique.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem second {p : Program} {V : View} {x y z : Int} {f : File} (spec : Spec p V)
    (entry : EntryB p f x y z) (ab : f.a ≠ f.b) (ac : f.a ≠ f.c) (bc : f.b ≠ f.c)
    (fx : Fits x) (fy : Fits y) (fz : Fits z) : Complete p y := by
  intro γ post finish
  unfold EntryB Entry at entry
  rw [entry]
  apply To.wp Arguments.block
  apply To.wp Arguments.attempt
  apply To.wp Arguments.block
  let m : Memory := ({} : Memory).enter.enter
  have c : Context V [{},{}] m [] := Context.start V rfl
  have tr : initialWorld γ (.live [] [] {}) ⊢ heap γ m ∗ V.items γ [] := by
    change iprop(world γ {} ⊢ heap γ m ∗ V.items γ [])
    have keep : heap γ {} ⊢ heap γ m := heap.transport (fun _ _ h => h) rfl
    rw [View.items]
    iintro W
    ihave W := of_scalar.trans keep $$ W
    iframe
  refine tr.trans ?_
  change Goal p V γ m [] ((f.bodyB x y z).map Instr.exec ++ .leave :: pending f) post
  simp only [File.bodyB,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  refine empty spec c (by decide) ?_
  intro m₁ a ha c₁ size₁
  have init : m.blocks.size = 1 := rfl
  refine make spec c₁ fx (by omega) ?_
  intro m₂ b j hb c₂ size₂
  have ne : a.id ≠ b.id := by rw [ha,hb]; exact ab
  rw [← ha,← hb]
  refine assign spec c₂ ne (fun _ _ => rfl) (by omega) ?_
  intro m₃ c₃ size₃
  refine check spec c₃ (lookup c₃ (by simp [lexical])) (.refl _) (fun _ _ => rfl) (by omega) ?_
  intro m₄ c₄ size₄
  refine fresh spec c₄ (.refl _) (.refl _) rfl (lookup c₄ (by simp [lexical]))
    (fun _ _ => rfl) fy (by omega) ?_
  intro m₅ c₅ size₅
  refine assign spec c₅ ne (fun _ _ => rfl) (by omega) ?_
  intro m₆ c₆ size₆
  refine self spec c₆ ne (fun _ _ => rfl) (by omega) ?_
  intro m₇ c₇ size₇
  refine take spec c₇ ne (by rw [ha]; exact ac) (fun _ _ => rfl) (by omega) ?_
  intro m₈ d hd c₈ size₈
  have ad : a.id ≠ d.id := by rw [ha,hd]; exact ac
  have bd : b.id ≠ d.id := by rw [hb,hd]; exact bc
  rw [← hd]
  have permA : @List.Perm Item [⟨d,some (m₄.blocks.size,y)⟩,⟨b,none⟩,⟨a,none⟩]
      [⟨a,none⟩,⟨d,some (m₄.blocks.size,y)⟩,⟨b,none⟩] :=
    List.Perm.trans (.cons _ (.swap _ _ _)) (.swap _ _ _)
  have bound := lookup (d := a) c₈ (by simp [lexical,List.lookup,
    beq_eq_false_iff_ne.mpr ad,beq_eq_false_iff_ne.mpr ne])
  refine check spec c₈ bound permA (fun _ _ => rfl) (by omega) ?_
  intro m₉ c₉ size₉
  refine fresh spec c₉ (.swap _ _ _) (.swap _ _ _) rfl
    (lookup c₉ (by simp [lexical,List.lookup,beq_eq_false_iff_ne.mpr bd]))
    (fun _ _ => rfl) fz (by omega) ?_
  intro m₁₀ c₁₀ size₁₀
  refine clear spec c₁₀ (.swap _ _ _) (.swap _ _ _) rfl
    (lookup c₁₀ (by simp [lexical,List.lookup,beq_eq_false_iff_ne.mpr bd]))
    (fun _ _ => rfl) (by omega) ?_
  intro m₁₁ c₁₁ size₁₁
  exact read_throw finish spec c₁₁ (lookup c₁₁ (by simp [lexical]))
    (by simp only [List.length_cons,List.length_nil]; omega)

end Theseus.Library.Unique.Caller
