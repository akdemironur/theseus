import Theseus.Library.Unique.UseMove

/-! The normal-return pattern works for any representable initializer
and independent variable names. -/
namespace Theseus.Library.Unique.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def File.observations (f : File) (src dst : String) (row : Nat) : Nat → List Stmt
  | 0 => [.ret (some (read (f.atPos row 10) (f.atPos row 11) dst))]
  | n+1 => f.check row 7 src 1 :: f.observations src dst (row+1) n

def EntryMoves (p : Program) (f : File) (x : Int) (n : Nat) :=
  Entry p (f.make 4 13 f.a x :: f.move 5 13 f.b f.a :: f.observations f.a f.b 6 n)

private theorem ordinary (ss : List Stmt) : Object.Ordinary (ss.map Instr.exec ++ normal) := by
  intro m v
  induction ss with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem observe_empty {p : Program} {V : View} {x : Int} {f : File} {m : Memory}
    {a b : Site} {γ : GName} {post : Logic.Post} {row j n : Nat} (spec : Spec p V)
    (finish : Finish p γ x post) (c : Context V [{}] m [⟨b,some (j,x)⟩,⟨a,none⟩])
    (ne : a.id ≠ b.id) (space : m.blocks.size + n + 3 ≤ 2^31) :
    Goal p V γ m [⟨b,some (j,x)⟩,⟨a,none⟩]
      ((f.observations a.id b.id row n).map Instr.exec ++ normal) post := by
  induction n generalizing row m with
  | zero =>
    exact read_return finish spec c (lookup c (by simp [lexical]))
      (by simp only [List.length_cons,List.length_nil]; omega)
  | succ n ih =>
    have bound := lookup (d := a) c (by simp [lexical,List.lookup,beq_eq_false_iff_ne.mpr ne])
    simp only [File.observations,List.map_cons,List.cons_append]
    refine check spec c bound (.swap _ _ _) (ordinary _) (by omega) ?_
    intro out after size
    exact ih after (by omega)

theorem moves {p : Program} {V : View} {x : Int} {f : File} {n : Nat} (spec : Spec p V)
    (entry : EntryMoves p f x n) (distinct : f.a ≠ f.b) (fits : Fits x)
    (room : n + 14 ≤ 2^31) : Complete p x := by
  intro γ post finish
  unfold EntryMoves Entry at entry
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
  change Goal p V γ m [] _ post
  simp only [List.map_cons,List.cons_append]
  refine make spec c fits (by decide) ?_
  intro m₁ a j ha c₁ size₁
  have init : m.blocks.size = 1 := rfl
  rw [← ha]
  refine move spec c₁ (by rw [ha]; exact distinct) (ordinary _) (by omega) ?_
  intro m₂ b hb c₂ size₂
  have ne : a.id ≠ b.id := by rw [ha,hb]; exact distinct
  rw [← hb]
  exact observe_empty spec finish c₂ ne (by omega)

theorem first {p : Program} {V : View} {x : Int} {f : File} (spec : Spec p V)
    (entry : EntryA p f x) (distinct : f.a ≠ f.b) (fits : Fits x) : Complete p x :=
  moves (n := 1) (f := f) spec entry distinct fits (by decide)

end Theseus.Library.Unique.Caller
