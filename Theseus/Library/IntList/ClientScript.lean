import Theseus.Library.IntList.ClientPop

/-! The open client sees the shared list specification and no list
implementation. The largest variant uses 60 slots including all method
and destructor temporaries. Its return is the first payload after one
reversal and the last pushed payload after two reversals. -/
namespace Theseus.Library.IntList.Caller
open Logic Logic.Indexed

variable {p : Program} {V : View} {m : Memory} {γ : Iris.GName} {f : File} {r : Places}
  {n t : Node} {row : Nat} {twice reuse : Bool} {z old : Int} {u : Input} {post : Logic.Post}

private theorem ordinary (ss : List Stmt) : Object.Ordinary (ss.map Instr.exec ++ normal) := by
  induction ss with
  | nil => exact fun _ _ => rfl
  | cons _ _ ih => exact ih

private theorem tail (spec : Spec p V) (ctx : Context V m f r [n] [t])
    (last : Finish p γ (if twice then z else n.value) post) (fits : Fits z)
    (room : m.blocks.size + 24 ≤ 2^31) :
    Goal p V γ m f r [n] [t] old ((f.tail row z twice).map Instr.exec ++ normal) post := by
  cases twice <;> simp only [File.tail,↓reduceIte,Bool.false_eq_true,List.cons_append,List.nil_append,
    List.map_cons,List.map_nil] at last ⊢
  · refine push_left spec ctx fits (fun _ _ => rfl) (by omega) ?_
    intro m₁ c₁ h₁
    refine Caller.reverse spec c₁ (fun _ _ => rfl) (by change m₁.blocks.size + 4 ≤ 2^31; omega) ?_
    intro m₂ c₂ h₂
    change m₂.blocks.size = m₁.blocks.size + 4 at h₂
    exact early last spec c₂ (by change m₂.blocks.size+2+2+1+2+1 ≤ 2^31; omega)
  · refine push_left spec ctx fits (fun _ _ => rfl) (by omega) ?_
    intro m₁ c₁ h₁
    refine Caller.reverse spec c₁ (fun _ _ => rfl) (by change m₁.blocks.size + 4 ≤ 2^31; omega) ?_
    intro m₂ c₂ h₂
    change m₂.blocks.size = m₁.blocks.size + 4 at h₂
    refine Caller.reverse spec c₂ (fun _ _ => rfl) (by change m₂.blocks.size + 4 ≤ 2^31; omega) ?_
    intro m₃ c₃ h₃
    change m₃.blocks.size = m₂.blocks.size + 4 at h₃
    exact early last spec c₃ (by change m₃.blocks.size+2+2+1+2+1 ≤ 2^31; omega)

private theorem optional (spec : Spec p V) (ctx : Context V m f r [n] [t])
    (last : Finish p γ (if twice then z else n.value) post)
    (first : Fits n.value) (next : Fits z) (room : m.blocks.size + 35 ≤ 2^31) :
    Goal p V γ m f r [n] [t] old (((f.reuse n.value reuse ++
      f.tail (if reuse then 13 else 10) z twice).map Instr.exec) ++ normal) post := by
  cases reuse with
  | false => exact tail spec ctx last next (by omega)
  | true =>
    simp only [File.reuse,↓reduceIte,List.cons_append,List.nil_append,List.map_cons]
    have ok := ordinary (f.tail 13 z twice)
    refine Caller.clear spec ctx ok (by change m.blocks.size+2 ≤ 2^31; omega) ?_
    intro m₁ c₁ h₁
    change m₁.blocks.size = m.blocks.size + 2 at h₁
    refine Caller.clear spec c₁ ok (by change m₁.blocks.size+1 ≤ 2^31; omega) ?_
    intro m₂ c₂ h₂
    change m₂.blocks.size = m₁.blocks.size + 1 at h₂
    refine push_left spec c₂ first ok (by omega) ?_
    intro m₃ c₃ h₃
    exact tail spec c₃ last next (by omega)

theorem script (entry : Entry p f u) (distinct : f.Distinct) (fits : u.Fits) (spec : Spec p V) :
    Complete p u.answer := by
  intro γ post last
  rw [entry]
  apply To.wp Arguments.block
  simp only [File.body,List.cons_append,List.nil_append,List.map_cons]
  refine start spec distinct fits.1 ?_
  intro m r c size
  have ok := ordinary (f.reuse u.x u.reuse ++ f.tail (if u.reuse then 13 else 10) u.z u.twice)
  refine skip spec c ok (by omega) ?_
  intro m₁ c₁ h₁
  refine push_left spec c₁ fits.2.1 ok (by omega) ?_
  intro m₂ c₂ h₂
  refine push_right spec c₂ fits.2.2.1 ok (by omega) ?_
  intro m₃ c₃ h₃
  exact optional (reuse := u.reuse) (twice := u.twice) spec c₃ last fits.2.1 fits.2.2.2 (by omega)

end Theseus.Library.IntList.Caller
