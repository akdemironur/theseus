import Theseus.Terminal.TransformRefutation

/-! Probe output is untrusted. Recompute predictions from the reviewed
    relation and accept only a counterexample inside the requested search. -/
namespace Theseus.Terminal.TransformWitness
open Lean Transform

private def low : Int := -2147483648
private def xs : List Int := [low, low, -1, 0, 1]
private def domain : List Int := [low, -1, 0, 1, 2]

private def row (tag : String) (observed : Int) (expected : Json) : Json :=
  obj [("kind", js tag), ("xs", toJson xs), ("key", toJson 0),
    ("observed", toJson observed), ("expected", expected)]

private def seen (kind : Transform) (j : Json) : Bool :=
  match Witness.read? j kind xs.length domain with
  | some w => w.json kind == j
  | none => false

private def lost := (row "multiplicity" 0 (toJson 2)).setObjVal! "value" (toJson low)

private def partitionRows (kind : Transform) (n : Nat) (first : List Int) (wrong : Int) : Bool :=
  let boundary := row "boundary" (-1) (toJson n)
  let cell := (row "cell" wrong (toJson first)).setObjVal! "index" (toJson 0)
  seen kind boundary && seen kind cell && seen kind lost &&
    seen kind (lost.setObjVal! "observed" (toJson 3)) &&
    !seen kind (boundary.setObjVal! "expected" (toJson (n + 1))) &&
    !seen kind (boundary.setObjVal! "observed" (toJson n)) &&
    !seen kind (cell.setObjVal! "expected" (toJson [wrong])) &&
    !seen kind (cell.setObjVal! "index" (toJson xs.length)) &&
    first.all fun x => !seen kind (cell.setObjVal! "observed" (toJson x))

#guard partitionRows (.keyed .lt) 3 [low, -1] 0
#guard partitionRows (.keyed .le) 4 [low, -1, 0] 1
#guard partitionRows (.keyed .gt) 1 [1] 0
#guard partitionRows (.keyed .ge) 2 [0, 1] (-1)

private def rejected (j : Json) : Bool := (Witness.read? j (.keyed .lt) xs.length domain).isNone

-- Counts are bounded by the buffer size. The value must occur in this input,
-- even if the search alphabet also includes other legal integers.
#guard rejected (lost.setObjVal! "observed" (toJson (-1 : Int)))
#guard rejected (lost.setObjVal! "observed" (toJson 6))
#guard rejected (lost.setObjVal! "observed" (toJson 2))
#guard rejected (lost.setObjVal! "expected" (toJson 1))
#guard rejected ((row "multiplicity" 1 (toJson 0)).setObjVal! "value" (toJson 2))
#guard rejected (lost.setObjVal! "key" (toJson 3))
#guard rejected (lost.setObjVal! "xs" (toJson [low, low, 3]))
#guard (Witness.read? lost (.keyed .lt) 4 domain).isNone

-- A mixed shape, missing field or inapplicable projection must be rejected.
#guard rejected (lost.setObjVal! "index" (toJson 0))
#guard rejected (lost.setObjVal! "value" (js "-2147483648"))
#guard rejected (lost.setObjVal! "kind" (js "unknown"))
#guard ["key", "xs", "kind", "observed", "expected", "value"].all fun k =>
  rejected (without lost [k])
#guard !seen (.keyed .eq) lost && !seen (.keyed .ne) lost
#guard !seen .reverse (without lost ["key"])
#guard !seen .sort012 ((without lost ["key"]).setObjVal! "xs" (toJson [0, 1, 0])
  |>.setObjVal! "value" (toJson 0))

end Theseus.Terminal.TransformWitness
