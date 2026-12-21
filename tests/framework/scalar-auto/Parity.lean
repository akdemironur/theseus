import Automatic
import Check
import tests.framework.KernelDeps

/-! Downstream only. The synthesis modules cannot import these baseline
    proofs or use the old contracts to discover an annotation. -/
namespace Demo.Auto
open Theseus Framework.Buffer Framework.Buffer.Scalar Logic

theorem countOriginal : CountEqual.spec := Count.correct
theorem lowerOriginal : LowerBound.spec := Lower.correct

theorem lowerQuery : Query "_Z11lower_boundPKiii" 6 LowerBound.allowed
    (fun xs key => LowerBound.answer key xs) := by
  intro γ m a g xs key i ptr len arg valid room runtime within range data size value
  apply Lower.correct.call key valid room runtime within range
  exact .cons data (.cons size (.cons value .nil))

theorem countQuery : Query "_Z11count_equalPKiii" 5 CountEqual.allowed
    (fun xs key => xs.count key) := by
  intro γ m a g xs key i ptr len arg valid room runtime within range data size value
  apply Count.correct.call key valid room runtime within range
  exact .cons data (.cons size (.cons value .nil))

theorem lowerEmpty : Zero "_Z11lower_boundPKiii" 6 := by
  intro key i k
  exact (Lower.correct empty key ⟨by decide,.nil⟩ (by decide) i k [] [0,1,2]
    [.num key,.num 0,.ptr ⟨0,0⟩] rfl).2

theorem countEmpty : Zero "_Z11count_equalPKiii" 5 := by
  intro key i k
  exact (Count.correct empty key (Nat.zero_le _) (by decide) i k [] [0,1,2]
    [.num key,.num 0,.ptr ⟨0,0⟩] rfl).2

open Lean Theseus.Tests

set_option maxHeartbeats 16000000 in
run_meta do
  let env ← getEnv
  let blocked := [``CountEqual.correct, ``LowerBound.correct, ``CountEqual.countLoop,
    ``LowerBound.searchLoop, ``LowerBound.partition, ``LowerBound.half, ``CountEqual.advanceCount,
    ``Demo.lowerQuery, ``Demo.countQuery, ``Demo.lowerEmpty, ``Demo.countEmpty, ``Demo.exampleMain]
  for (main,client,zero,proof,peer) in [(``countOriginal, ``countQuery, ``countEmpty, ``Count.correct, `Demo.Auto.Lower),
      (``lowerOriginal, ``lowerQuery, ``lowerEmpty, ``Lower.correct, `Demo.Auto.Count)] do
    checkPass env [main] (peer :: blocked) [proof]
    checkPass env [client] (peer :: blocked) [proof, ``Contract.call, ``wp_call_args, ``call_args_order,
      ``Logic.Indexed.slice.lookup, ``Framework.Buffer.Frame.restore]
    checkPass env [zero] (peer :: blocked) [proof, ``Demo.empty]

#print axioms countOriginal
#print axioms lowerOriginal
#print axioms lowerQuery
#print axioms countQuery
#print axioms lowerEmpty
#print axioms countEmpty
end Demo.Auto
