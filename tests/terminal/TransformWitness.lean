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

#guard partitionRows (.keyed .partition .lt) 3 [low, -1] 0
#guard partitionRows (.keyed .partition .le) 4 [low, -1, 0] 1
#guard partitionRows (.keyed .partition .gt) 1 [1] 0
#guard partitionRows (.keyed .partition .ge) 2 [0, 1] (-1)

#guard partitionRows (.keyed .partition .eq) 1 [0] (-1)
#guard partitionRows (.keyed .partition .ne) 4 [low, -1, 1] 0
#guard !seen (.keyed .compact .lt) lost && !seen (.keyed .compact .ge) lost

private def rejected (j : Json) : Bool := (Witness.read? j (.keyed .partition .lt) xs.length domain).isNone

-- Counts are bounded by the buffer size. The value must occur in this input,
-- even if the search alphabet also includes other legal integers.
#guard rejected (lost.setObjVal! "observed" (toJson (-1 : Int)))
#guard rejected (lost.setObjVal! "observed" (toJson 6))
#guard rejected (lost.setObjVal! "observed" (toJson 2))
#guard rejected (lost.setObjVal! "expected" (toJson 1))
#guard rejected ((row "multiplicity" 1 (toJson 0)).setObjVal! "value" (toJson 2))
#guard rejected (lost.setObjVal! "key" (toJson 3))
#guard rejected (lost.setObjVal! "xs" (toJson [low, low, 3]))
#guard (Witness.read? lost (.keyed .partition .lt) 4 domain).isNone

-- A mixed shape, missing field or inapplicable projection must be rejected.
#guard rejected (lost.setObjVal! "index" (toJson 0))
#guard rejected (lost.setObjVal! "value" (js "-2147483648"))
#guard rejected (lost.setObjVal! "kind" (js "unknown"))
#guard ["key", "xs", "kind", "observed", "expected", "value"].all fun k =>
  rejected (without lost [k])
#guard !seen (.keyed .compact .eq) lost && !seen (.keyed .compact .ne) lost
#guard !seen .reverse (without lost ["key"])
#guard !seen .sort012 ((without lost ["key"]).setObjVal! "xs" (toJson [0, 1, 0])
  |>.setObjVal! "value" (toJson 0))

-- With key 0 no index belongs to the prefix. The observed first
-- cell must equal the original value and no scalar result can be observed.
private def changed := (row "cell" 0 (toJson [low])).setObjVal! "index" (toJson 0)
#guard seen (.update .indexPrefix) changed
#guard !seen (.update .indexPrefix) (without changed ["key"])
#guard !seen (.update .indexPrefix) (changed.setObjVal! "key" (toJson 1))
#guard !seen (.update .indexPrefix) lost
#guard !seen (.update .indexPrefix) (row "boundary" 1 (toJson 0))

private def answer (tested : Nat) (w : Json) : Json :=
  obj [("tested", toJson tested), ("witness", w)]

private def scope : SearchScope := .examples [
  ⟨xs, xs, .boundary 2 5⟩, ⟨xs, xs, .boundary 0 3⟩]

private def proposal (tested : Nat) (w : Json) :=
  scope.witness? (.keyed .partition .lt) (answer tested w)

-- A valid prediction on the wrong row, another key or a permutation
-- of the reviewed input is still outside the requested replay.
#guard (proposal 2 lost).isSome
#guard (proposal 0 lost).isNone
#guard (proposal 1 lost).isNone
#guard (proposal 3 lost).isNone
#guard (proposal 2 (lost.setObjVal! "key" (toJson 2))).isNone
#guard (proposal 2 (lost.setObjVal! "xs" (toJson xs.reverse))).isNone
#guard (proposal 2 (lost.setObjVal! "xs" (toJson (xs.take 2)))).isNone
#guard (scope.witness? (.keyed .partition .lt) (obj [("witness",lost)])).isNone

-- A diagnostic example must both identify the transform and rule out a
-- no-op with the same return, allowing every legal partition order.
private def hasEffect (kind : Transform) : Bool :=
  let s := kind.effectExample
  (Transform.all.filter (·.accepts s)) == [kind] && !kind.unchangedAllowed [s]

theorem distinguishing_outputs : Transform.all.all hasEffect = true := by
  simp only [Transform.all, List.all_cons, List.all_nil, Bool.and_eq_true]
  repeat' first | exact rfl | apply And.intro | decide +kernel
  -- Reduce mergeSort on the concrete probe for the color-domain comparisons.
  all_goals
    simp only [hasEffect, Transform.all, Transform.effectExample, Transform.representative,
      Transform.accepts, unchangedAllowed, List.all_cons, List.all_nil, List.filter_cons,
      List.filter_nil, probe]
    simp [pairRule?, Framework.Buffer.Mutable.PairCoverage.completeProbe, List.mergeSort]
    <;> decide +kernel

-- The search runs each complete input exactly once, within the same
-- signed integer and buffer bounds as a user-supplied example.
#guard Transform.all.all fun kind =>
  let samples := kind.boundarySamples
  let fits := fun x : Int => low ≤ x && x ≤ 2147483647
  !samples.isEmpty && samples.length ≤ 32 &&
    (samples.map Sample.input).eraseDups.length == samples.length &&
    samples.all fun s =>
      s.xs.length ≤ 16 && s.after.length == s.xs.length &&
      s.xs.all fits && s.after.all fits && fits s.input.2 && kind.accepts s

-- All three rows have the same multiplicity of low. A correct prediction
-- alone cannot establish which input the search tested.
private def boundaryKind : Transform := .keyed .partition .lt
private def boundaryScope : SearchScope := .boundaries [
  boundaryKind.representative xs 2,
  boundaryKind.representative xs.reverse 0,
  boundaryKind.representative xs 0]

private def boundaryProposal (tested : Nat) (w : Json) :=
  (boundaryScope.witness? boundaryKind (answer tested w)).map Prod.snd

#guard boundaryScope.fields == [("search", js "boundaries")]
#guard boundaryScope.size boundaryKind == 3
#guard boundaryProposal 1 (lost.setObjVal! "key" (toJson 2)) ==
  some [("origin", obj [("boundary", toJson 0)])]
#guard boundaryProposal 2 (lost.setObjVal! "xs" (toJson xs.reverse)) ==
  some [("origin", obj [("boundary", toJson 1)])]
#guard boundaryProposal 3 lost == some [("origin", obj [("boundary", toJson 2)])]
#guard (boundaryProposal 0 lost).isNone
#guard (boundaryProposal 1 lost).isNone
#guard (boundaryProposal 2 lost).isNone
#guard (boundaryProposal 4 lost).isNone
#guard (boundaryProposal 3 (lost.setObjVal! "key" (toJson 2))).isNone
#guard (boundaryProposal 3 (lost.setObjVal! "xs" (toJson xs.reverse))).isNone
#guard (boundaryProposal 3 (lost.setObjVal! "index" (toJson 0))).isNone
#guard (boundaryProposal 3 (lost.setObjVal! "expected" (toJson 1))).isNone

end Theseus.Terminal.TransformWitness
