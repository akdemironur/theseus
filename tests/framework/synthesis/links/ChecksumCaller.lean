import ChecksumClient
import ChecksumProgram

/-! This consumer is compiled against a loan and a list specification.
It uses the numeric result, the reordered data and scope retirement. -/
namespace Theseus.Tests.SumClient
open Library Library.IntList Library.IntList.Caller Logic Logic.Indexed

def file : File := ⟨"tests/framework/synthesis/links/checksum.cpp","d19","d20","d21"⟩
def body (f : File) : List Stmt :=
  [f.constructor 4 f.a,f.constructor 5 f.b,f.output 7,
    f.pop 7 (lit (f.pos 7 36) 1),f.push 8 f.a 34,f.push 9 f.b 9,f.push 10 f.a 71,
    check f,f.pop 12 (value (f.pos 12 36) f.out),.ret (some (lit (f.pos 13 10) 2))]

set_option maxRecDepth 4096 in
theorem entry : initial SumInput.program =
    .live [.exec (.block (body file)),.endCall "main" .int] [] {} := rfl

theorem caller {split : Split} (release : Open split) (spec : Spec SumInput.program concrete)
    (op : Loan SumInput.program split) : Complete SumInput.program 34 := by
  intro γ post last
  rw [entry]
  apply To.wp Arguments.block
  simp only [body,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  refine start spec (by decide) (by unfold Fits; decide) ?_
  intro m r c size
  refine skip spec c (fun _ _ => rfl) (by omega) ?_
  intro m₁ c₁ h₁
  refine push_left spec c₁ (by unfold Fits; decide) (fun _ _ => rfl) (by omega) ?_
  intro m₂ c₂ h₂
  refine push_right spec c₂ (by unfold Fits; decide) (fun _ _ => rfl) (by omega) ?_
  intro m₃ c₃ h₃
  refine push_left spec c₃ (by unfold Fits; decide) (fun _ _ => rfl) (by omega) ?_
  intro m₄ c₄ h₄
  refine compareResult release op c₄ (fun _ _ => rfl) (by omega) ?_
  intro m₅ c₅ h₅
  exact early last spec c₅ (by change m₅.blocks.size+2+2+1+2+1 ≤ 2^31; omega)

#print axioms entry
#print axioms caller
end Theseus.Tests.SumClient
