import Theseus.Framework.DiscoverResidue

namespace Theseus.Framework.Buffer.Discovery.Synthetic
open Linear Mutable.Flow

private def x := Val.var "x"
private def y := Val.var "y"
private def origin : Val :=
  .op "-" (.op "-" (.op "*" (.lit 2) (.var "n")) (.var "k")) (.lit 3)

private def step (dx dy : Val) : Path := ⟨[],[("x",dx),("y",dy)],[]⟩
private def s (paths : List Path) (start : Val := origin) : Space :=
  { ids := ["n","k","x","y"]
    signed := ["k","x"]
    plan := { (default : Plan) with locals := [("x",start),("y",.lit 1)], paths := paths } }

private def check : Except String Unit := do
  let p := step (.op "+" (.op "*" (.lit 5) x) (.lit 8)) (.op "+" y (.lit 9))
  let q := step (.op "-" x (.lit 12)) (.op "-" y (.lit 6))
  let z := step x y
  let first : Form × Nat := (⟨[-2,1,1,0],3⟩,4)
  let second : Form × Nat := (⟨[0,0,0,1],-1⟩,3)
  unless (s [p,q,z]).residues == [first,second] do throw "path content"
  unless (s [q,z,p]).residues == [first,second] do throw "path order"
  unless (s [p,q,step (.read 0 y) y]).residues == [second] do throw "unsupported image"
  unless (s [p,q,step (.op "+" x (.lit 5)) y]).residues == [second] do throw "coprime bias"
  unless (s [p,q,step (.op "*" x y) y]).residues == [second] do throw "nonlinear image"
  unless (s [p,q] y).residues == [second] do throw "mutable initializer"
  unless (s [p,q] (.read 0 y)).residues == [second] do throw "unknown initializer"
  unless (s [z]).residues.isEmpty && (s []).residues.isEmpty do throw "zero changes"
  let observed := { s [p,q] with observed := true }
  unless observed.residues == [(⟨[-2,1,1,0,0],3⟩,4),(⟨[0,0,0,1,0],-1⟩,3)] do
    throw "observer coordinate"

run_meta do
  match check with
  | .ok _ => Lean.logInfo "nine structural checks passed"
  | .error e => throwError "residue failure {e}"

theorem mixedStep (x y n k : Int) (h : (x - (2*n-k-3)) % 4 = 0) :
    (5*x + 8 - (2*n-k-3)) % 4 = 0 ∧ (x - 12 - (2*n-k-3)) % 4 = 0 ∧
    (x + 4*y - (2*n-k-3)) % 4 = 0 := by omega
#print axioms mixedStep
end Theseus.Framework.Buffer.Discovery.Synthetic
