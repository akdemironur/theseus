import Theseus.Library.RefArray.NumberLifetime
import Theseus.Library.RefArray.Construction
import Theseus.Library.RefArray.Links
import Theseus.Logic.Normal

/-! The integer caller selects a pair, exchanges it and reads the
first slot. The body proof is the generic four-instantiation proof. -/
namespace Theseus.Library.RefArray
open Caller Logic

def numberFile : File :=
  let atPos := fun r c : Nat => "examples/library/ref_a.cpp:" ++ toString r ++ ":" ++ toString c
  ⟨"d59","d60","d61","d62",atPos 4 13,atPos 5 13,atPos 6 18,
    fun i => atPos 6 (19+4*i),fun i => atPos 6 (20+4*i),atPos 7 33,atPos 7 34,
    ⟨[⟨atPos 8 5,atPos 8 29⟩],atPos 9 12,atPos 9 17,0⟩⟩

theorem numberRequest : Request Selection.int2.template numberFile [] true := by
  constructor <;> decide

set_option maxRecDepth 8192 in
theorem numberEntry : Caller.Entry numbers Selection.int2.template numberFile integers []
    (Numbers.pre numberFile 7 42) := by rfl

theorem verifiedNumbers : VerifiedMain numbers (· = 42) (fun _ => False) :=
  Numbers.verify numberEntry numberRequest (by unfold Fits; omega) (by unfold Fits; omega)
    (by decide) (numbers_spec linkNumbers true) (setup_link linkNumbers .int2)

theorem safeNumbers : NormalResult numbers 42 := verifiedNumbers.normal

end Theseus.Library.RefArray
