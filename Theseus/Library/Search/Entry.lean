import Theseus.Library.Search.ClientSyntax
import Theseus.Library.Search.Pointer
import Theseus.Library.Search.Cursor

namespace Theseus.Library.Search
open Caller Logic

def pointerInput : Input := ⟨.int4,.raw,[7],[7,7,2],[],7⟩
def cursorInput : Input := ⟨.uint2,.object,[5],[9],[],5⟩

def pointerFile : File :=
  let atPos := fun row col : Nat => "examples/library/search_pointer.cpp:" ++
    toString row ++ ":" ++ toString col
  ⟨"d40","d41",atPos 4 13,fun i => atPos 4 (14+3*i),
    ⟨atPos 5 25,fun u => atPos 5 (match u with | .first => 26 | .last => 30 | .key => 34)⟩,
    atPos 6 12,atPos 6 16,atPos 6 38,atPos 6 41⟩

def cursorFile : File :=
  let atPos := fun row col : Nat => "examples/library/search_cursor.cpp:" ++
    toString row ++ ":" ++ toString col
  ⟨"d40","d41",atPos 4 18,fun i => atPos 4 (19+4*i),
    ⟨atPos 5 30,fun u => atPos 5 (match u with | .first => 31 | .last => 35 | .key => 39)⟩,
    atPos 6 12,atPos 6 16,atPos 6 37,atPos 6 40⟩

theorem entryPointer : Caller.Entry pointerFile pointerInput pointer := by
  constructor <;> rfl

theorem entryCursor : Caller.Entry cursorFile cursorInput cursor := by
  constructor <;> rfl

theorem pointerConditions : Conditions pointerFile pointerInput := by
  refine ⟨by decide,rfl,?_⟩
  intro z hz
  simp [pointerInput,Input.full] at hz
  simp [pointerInput,Input.d,Selection.template,Scalar.fits]
  omega

theorem cursorConditions : Conditions cursorFile cursorInput := by
  refine ⟨by decide,rfl,?_⟩
  intro z hz
  simp [cursorInput,Input.full] at hz
  simp [cursorInput,Input.d,Selection.template,Scalar.fits]
  omega

end Theseus.Library.Search
