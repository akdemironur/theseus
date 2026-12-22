import RoleChecks
import Theseus.Framework.DiscoverQuery

namespace ScalarInputControls.Bounds
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable.Flow Framework.Buffer.Discovery
open Linear

-- ABI x, pointer, z, n, w.  Search axes n, x, i, hi, z, w.
def sum : Expr := .binary ip "+" (.binary ip "+" (cell "x") (cell "z")) (cell "w")
def down := Stmt.eval (.unary il "--" false (.var il "hi"))
def unknown := Stmt.eval (.binary il "=" (.var il "hi")
  (.binary ip "*" (cell "z") (cell "w")))

def candidate (other : Stmt) (first := down) : Except String Space := do
  let body : Stmt := .block [
    .decl (param "i") (num 0), .decl (param "hi") sum,
    .loop (test (cell "i") (cell "n")) (.block [
      .branch (test (cell "x") (cell "z")) first other, bump "i"]) .skip true,
    .ret (some (cell "hi"))]
  return Space.ofScalars (← discoverScalars {wide with body})

def expected : Form := ⟨[0,-1,0,1,-1,-1],0⟩

-- Both branches are possible. A stationary branch is compatible with the
-- upper bound. One rising or unknown successor must disable the row.
#guard (Id.run do
  let .ok s := candidate .skip | return false
  let f := s.axis 3
  return s.ids == ["n","x","i","hi","z","w"] &&
    s.initialBounds [f, f.offset 9, f, f.mul (-1)] == [expected] &&
    !(s.directions.contains expected) && !(s.conserved.contains expected) &&
    (s.initialBounds s.directions).contains expected)

#guard (Id.run do
  for (x,y) in [(down,bump "hi"),(bump "hi",down),(down,unknown),(.skip,.skip)] do
    let .ok s := candidate y x | return false
    let f := s.axis 3
    unless (s.initialBounds [f,f.mul (-1)]).isEmpty do return false
  return true)

#guard (Id.run do
  let .ok s := candidate (bump "hi") .skip | return false
  let f := s.axis 3
  return s.initialBounds [f,f.mul (-1)] == [expected.mul (-1)])

#guard (Id.run do
  let .ok s := candidate .skip | return false
  let .ok verdict := suggest s | return false
  return verdict.invariant.contains expected &&
    verdict.log.any (·.startsWith "initial bound "))

def domain (_ : List Int) (k : Fin 3 → Int) := k 2 ≤ k 1 ∧ k 0 < k 2
def response (_ : List Int) (k : Fin 3 → Int) (_ : List Int) (v : Value) :=
  v = Value.num (k 0 + k 1 + k 2)
def reverseDomain (_ : List Int) (k : Fin 3 → Int) := k 1 ≤ k 2
def unsupported (_ : List Int) (k : Fin 3 → Int) := k 3 ≤ k 1

run_cmd Lean.Elab.Command.liftTermElabM do
  let .ok s := candidate .skip | throwError "invalid probe"
  let q ← readQuery s ``domain ``response
  let x := s.axis 1
  let z := s.axis 4
  let w := s.axis 5
  unless q.domain == [w.minus z,(x.minus w).offset 1] do
    throwError "unexpected domain {repr q.domain}"
  unless q.result == [expected,expected.mul (-1)] do
    throwError "unexpected response {repr q.result}"
  let swapped ← readQuery s ``reverseDomain ``response
  unless swapped.domain == [z.minus w] do throwError "second and third projections crossed"
  -- Lean can wrap a Fin numeral. A missing ABI coordinate must not
  -- accidentally index the length or a local, even for this notation.
  let omitted ← readQuery s ``unsupported ``response
  unless omitted.domain.isEmpty do throwError "unsupported projection used as a fact"

end ScalarInputControls.Bounds
