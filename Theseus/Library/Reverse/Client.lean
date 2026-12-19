import Theseus.Library.Reverse.ClientScript

/-! Open proof for examples/library/reverse.cpp. -/

namespace Theseus.Library.Reverse.Client

def three (x y : Int) : Check :=
  .either 7 (.either 7 (.cell 7 1 x) (.cell 21 2 20)) (.cell 35 3 y)

def actions : List Action :=
  [.reverse 15 1 3,
   .check 16 54 (three 30 10) 1,
   .reverse 17 1 3,
   .check 18 54 (three 10 30) 2,
   .check 19 38 (.either 7 (.cell 7 0 7) (.cell 20 4 9)) 3]

theorem caller {p : Program} {fn : String} {l : Position}
    (entry : Entry p (handwritten l) fn [7,10,20,30,9] 42 actions)
    (spec : Spec p fn) : Logic.VerifiedMain p (· = 42) (fun _ => False) := by
  refine Script.verify entry (by simp [handwritten]) (by decide) (by decide)
    (by decide) (by simp [Logic.Fits]) (by unfold Logic.Fits; decide) ?_
  refine Script.reverse (left := [7]) (xs := [10,20,30]) (right := [9]) spec ?_
  refine Script.check (by simp [three,Check.valid,Logic.Fits]) ?_
  refine Script.reverse (left := [7]) (xs := [30,20,10]) (right := [9]) spec ?_
  refine Script.check (by simp [three,Check.valid,Logic.Fits]) ?_
  exact Script.check (by simp [Check.valid,Logic.Fits]) Script.returnFrame

end Theseus.Library.Reverse.Client
