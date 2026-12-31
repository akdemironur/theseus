import Theseus.Terminal.QueryBridge

namespace Theseus.Terminal.QueryBridge

private def original := include_str "../../examples/terminal/readings/Reviewed.lean"

private def testRoundTrip (xs : List Int) (key : Int) (expected : Nat) (observed : Int) : Bool :=
  let stmt := (refutation? original "reviewed" xs key expected observed).getD ""
  witness? original "reviewed" stmt == some (xs, key, expected, observed) &&
  witness? original "another" stmt == none &&
  witness? original "reviewed" (stmt.replace "¬ Expected p" "True") == none &&
  witness? original "reviewed" (stmt.replace "observedValue : Int" "observedValue : Nat") == none &&
  witness? original "reviewed" (stmt ++ "\n") == none

#guard testRoundTrip [] (-7) 0 1
#guard testRoundTrip [-3, 0, 1] 1 2 (-1)
#guard testRoundTrip (List.replicate 16 (-2147483648)) 2147483647 0 16
#guard witness? original "reviewed" original == none
#guard witness? original "reviewed" ((refutation? original "reviewed" [0] 0 1 1).getD "") == none
#guard witness? original "reviewed" ((refutation? original "reviewed" [2147483648] 0 0 1).getD "") == none

end Theseus.Terminal.QueryBridge
