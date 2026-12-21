import Theseus.Framework.DiscoverSpace

/-! Path-local proposals for quotients of affine expressions by positive
integer literals. The caller must prove numerator nonnegativity and all
operation bounds independently during replay. No row is a proof. -/
namespace Theseus.Framework.Buffer.Discovery
open Mutable.Flow Linear

/-- The first fresh column is `base`. A caller can reserve additional
coordinates between the ordinary state and the first quotient. -/
structure Division where
  space : Space
  path : Path
  base : Nat
  terms : List Val
  facts : List Form
  deriving Inhabited

namespace Division

def width (d : Division) := d.base + d.terms.length

private def pad (n : Nat) (f : Form) : Form :=
  { f with coeffs := f.coeffs ++ List.replicate (n - f.coeffs.length) 0 }

private def unitAt (n j : Nat) : Form :=
  ⟨(List.range n).map (fun i => if i == j then 1 else 0), 0⟩

/-- Reify a value in this fixed column space. An unseen quotient stays
unknown. Supply its expression as an extra root when building the space. -/
def affine (d : Division) : Val → Option Form
  | .var id => do
    guard (!id.isEmpty)
    return pad d.width (← d.space.affine (.var id))
  | .lit n => some (pad d.width (d.space.lit n))
  | .read .. => none
  | v@(.op op x y) => do
    if op == "/" then
      guard (d.terms.contains v)
      return unitAt d.width (d.base + d.terms.idxOf v)
    let l ← d.affine x
    let r ← d.affine y
    match op with
    | "+" => return l.plus r
    | "-" => return l.minus r
    | "*" => if l.closed then return r.mul l.bias else if r.closed then return l.mul r.bias else none
    | _ => none

/-- One image per original state coordinate. Ghosts are managed by the
caller and quotient columns denote temporaries, never new state slots. -/
def images (d : Division) : List (Option Form) :=
  some (unitAt d.width 0) :: some (unitAt d.width 1) :: (d.space.ids.drop 2).map fun id =>
    (d.path.values.lookup id).bind d.affine

private def naturalRoots (s : Space) : Val → Bool
  | .var id => !s.signed.contains id
  | .read .. => false
  | .lit n => n ≥ 0
  | .op _ l r => naturalRoots s l && naturalRoots s r

/-- Postorder places any inner quotient before its uses. Read values remain
unknown, but a read's index can contribute a quotient coordinate. -/
private def collect : Val → List Val → List Val
  | .var _, acc | .lit _, acc => acc
  | .read _ i, acc => collect i acc
  | v@(.op op x y), acc =>
    collect x (collect y (if op == "/" then v :: acc else acc))

end Division

/-- Use the ordinary affine route if no supported quotient occurs. The
supplied width must cover both fixed arguments and all original locals.
The extra roots may include separately queried indices. -/
def Space.division (s : Space) (q : Path) (width : Nat) (extra : List Val := []) :
    Option Division := do
  guard (s.ids.length ≥ 2 && width ≥ s.width)
  let roots := s.plan.guard :: (q.tests.map Prod.fst ++ q.values.map Prod.snd ++
    q.writes.flatMap (fun (i,v) => [i,v]) ++ extra)
  let mut d : Division := ⟨s,q,width,[],[]⟩
  for term in (roots.foldr Division.collect []).eraseDups do
    let .op "/" numerator (.lit divisor) := term | continue
    unless divisor > 0 && Division.naturalRoots s numerator do continue
    let some value := d.affine numerator | continue
    let n := Division.pad (d.width + 1) value
    let quotient := Division.unitAt (d.width + 1) d.width
    let rem := n.minus (quotient.mul divisor)
    -- Each row is at most zero. Over integers, rem < divisor is
    -- equivalent to rem + 1 - divisor ≤ 0.
    let rows := [n.mul (-1), rem.mul (-1), rem.offset (1 - divisor), quotient.mul (-1)]
    d := { d with terms := d.terms ++ [term], facts := d.facts ++ rows }
  guard (!d.terms.isEmpty)
  return { d with facts := d.facts.map (Division.pad d.width) }

/-- Candidate alignment of an indexed comparison with an ordered observation.
    True in the second component means the positive branch is below the cut.
    Replay must establish the equivalence using the user's predicate and order. -/
def access : Val → Option (Val × Bool)
  | .op op (.read 0 i) _ =>
    if ["<","<=",">",">="].contains op then some (i, op == "<" || op == "<=") else none
  | .op op _ (.read 0 i) =>
    if ["<","<=",">",">="].contains op then some (i, op == ">" || op == ">=") else none
  | _ => none

def Space.edges (s : Space) : Except String (List Edge) := do
  let mut edges := []
  for (q,i) in s.plan.paths.zipIdx do
    let d := (s.division q s.width).getD ⟨s,q,s.width,[],[]⟩
    let mut dnf := [d.facts]
    for (v,b) in (s.plan.guard,true) :: q.tests do
      let mut options := casesFor d.affine v b
      if s.observed then
        if let some (j,positive) := access v then
          if let some idx := d.affine j then
            let cut := s.axis s.ids.length
            let assumed := if positive == b then (idx.minus cut).offset 1 else cut.minus idx
            options := options.map (assumed :: ·)
      dnf := dnf.flatMap fun prev => options.map (prev ++ ·)
      if dnf.length > 64 then throw "guard splitting exceeded 64 arithmetic cases"
    for guards in dnf do
      edges := ⟨i,guards,s.observe d.images⟩ :: edges
  if edges.length > 128 then throw "more than 128 abstract edges"
  return edges.reverse

end Theseus.Framework.Buffer.Discovery
