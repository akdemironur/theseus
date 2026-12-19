import Theseus.Library.RefArray.ObjectLifetime
import Theseus.Library.RefArray.Construction
import Theseus.Library.RefArray.Links
import Theseus.Logic.Normal

/-! The tracked caller borrows each object twice. Its verified result
uses the newly designated element and the shared generic proof. -/
namespace Theseus.Library.RefArray
open Caller Logic

private def atPos (r c : Nat) := "examples/library/ref_b.cpp:" ++ toString r ++ ":" ++ toString c

def objectFile : File :=
  ⟨"d60","d61","d62","d63",atPos 5 15,atPos 6 15,atPos 7 22,
    fun i => atPos 7 (23+4*i),fun i => atPos 7 (24+4*i),atPos 8 37,atPos 8 38,
    ⟨[⟨atPos 9 5,atPos 9 29⟩],atPos 10 12,atPos 10 17,0⟩⟩

def objectLocations : Objects.Locations :=
  ⟨"d59",atPos 4 16,atPos 5 13,atPos 6 13,atPos 5 18,atPos 6 19⟩

theorem objectRequest : Request Selection.tracked4.template objectFile [false,true] true := by
  constructor <;> decide

theorem objectConditions : Objects.Conditions objectFile objectLocations 7 20 := by
  constructor <;> first | decide | unfold Fits; decide

set_option maxRecDepth 8192 in
theorem objectEntry : Caller.Entry objects Selection.tracked4.template objectFile
    (objectsOf (Objects.resource objectLocations)) [false,true]
    (Objects.pre objectFile objectLocations 7 20) := by rfl

theorem verifiedObjects : VerifiedMain objects (· = 20) (fun _ => False) :=
  Objects.verify objectEntry objectRequest trackedObjects objectConditions
    (objects_spec linkObjects false _) (setup_link linkObjects .tracked4)

theorem safeObjects : NormalResult objects 20 := verifiedObjects.normal

end Theseus.Library.RefArray
