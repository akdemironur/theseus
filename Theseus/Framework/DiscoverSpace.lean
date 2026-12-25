import Theseus.Framework.MutableFlow
import Theseus.Framework.DiscoverFM

/-! Derive an affine abstraction from substituted, versioned paths.
    Unknown arithmetic and unrepresented cell tests widen the relation.
    The abstraction proposes facts only. It never executes the program. -/
namespace Theseus.Framework.Buffer.Discovery

open Mutable.Flow Linear

structure Query where
  domain : List Form
  result : List Form
  permutation : Bool
  deriving Inhabited

structure Space where
  plan : Plan
  ids : List String
  signed : List String
  observed : Bool := false
  deriving Inhabited

namespace Space

private def data (ints : List String) : Val → Bool
  | .var id => ints.contains id
  | .read .. => true
  | .lit n => n < 0
  | .op _ l r => data ints l || data ints r

/-- Positions zero and one denote size and the optional scalar. The
    remaining coordinates follow the actual local declaration order. -/
private def prepare (p : Plan) (extra : List String) : Space := Id.run do
  let locals := p.locals.map Prod.fst
  let mut ints := p.arg.getD "" :: extra
  for _ in locals do
    for (id,v) in p.locals ++ p.paths.flatMap (·.values) do
      if !ints.contains id && data ints v then ints := id :: ints
  return ⟨p,p.len :: p.arg.getD "" :: locals,ints,false⟩

def ofPlan (p : Plan) : Space := prepare p []

def width (s : Space) := s.ids.length + (if s.observed then 1 else 0)

def lit (s : Space) (n : Int) : Form := ⟨List.replicate s.width 0,n⟩

def axis (s : Space) (j : Nat) : Form :=
  ⟨(List.range s.width).map fun i => if i == j then 1 else 0,0⟩

end Space

namespace Linear.Form

private def addRows : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x+y) :: addRows xs ys

def plus (a b : Form) : Form := ⟨addRows a.coeffs b.coeffs, a.bias + b.bias⟩
def mul (a : Form) (k : Int) : Form := ⟨a.coeffs.map (· * k), a.bias * k⟩
def minus (a b : Form) : Form := a.plus (b.mul (-1))
def offset (a : Form) (k : Int) : Form := {a with bias := a.bias + k}

def closed (a : Form) := a.coeffs.all (· == 0)
def showAs (a : Form) (vars : List String) : String := Id.run do
  let mut parts := []
  for (n,k) in vars.zip a.coeffs do
    if k == 1 then parts := n :: parts
    else if k != 0 then parts := ("(" ++ toString k ++ ") * " ++ n) :: parts
  if a.bias != 0 || parts.isEmpty then parts := ("(" ++ toString a.bias ++ ")") :: parts
  return "(" ++ String.intercalate " + " parts.reverse ++ ")"

/-- Substitution is simultaneous. A missing image only affects forms
    using that coordinate with a nonzero coefficient. -/
def subst (a : Form) (images : List (Option Form)) : Option Form := do
  guard (a.coeffs.length == images.length)
  let mut t := a.mul 0
  for (k,b) in a.coeffs.zip images do
    if k != 0 then t := t.plus ((← b).mul k)
  return t.offset a.bias

end Linear.Form

namespace Space

def affine (s : Space) : Val → Option Form
  | .var name => if s.ids.contains name then some (s.axis (s.ids.idxOf name)) else none
  | .lit n => some (s.lit n)
  | .op op x y => do
    let l ← s.affine x
    let r ← s.affine y
    match op with
    | "+" => return l.plus r
    | "-" => return l.minus r
    | "*" => if l.closed then return r.mul l.bias else if r.closed then return l.mul r.bias else none
    | _ => none
  | .read .. => none

/-- Coordinates whose initial values may be negative stay signed.
    A later use as an index needs a checked nonnegative conversion. -/
def classify (s : Space) : Space := Id.run do
  let mut ints := s.signed
  for (name,init) in s.plan.locals do
    if let some e := s.affine init then
      if !entails [(s.axis 0).mul (-1)] (e.mul (-1)) && !ints.contains name then
        ints := name :: ints
  for _ in s.plan.locals do
    for (name,v) in s.plan.paths.flatMap (·.values) do
      if !ints.contains name && data ints v then ints := name :: ints
  return {s with signed := ints}

/-- Analysis only. Append signed, identity-mapped coordinates after
    the real locals for the remaining immutable parameters. Use the original
    plan `p` for slot order, state construction and physical replay. -/
def ofScalars (p : Plan) : Space :=
  let extra := p.scalarIds.drop 1
  let fixed := extra.map fun id => (id, Val.var id)
  let paths := p.paths.map fun q => {q with values := q.values ++ fixed}
  (prepare {p with locals := p.locals ++ fixed, paths} extra).classify

def observe (s : Space) (rows : List (Option Form)) :=
  if s.observed then rows ++ [some (s.axis s.ids.length)] else rows

def images (s : Space) (bindings : List (String × Val)) : List (Option Form) :=
  s.observe (some (s.axis 0) :: some (s.axis 1) :: (s.ids.drop 2).map fun id =>
    (bindings.lookup id).bind s.affine)

/-- Disjunction of conjunctions. Keep strict and disequality alternatives
    distinct so that opposite directions of the same test are covered. -/
def casesFor (affine : Val → Option Form) (test : Val) (yes : Bool) : List (List Form) := Id.run do
  let .op op x y := test | return [[]]
  let some l := affine x | return [[]]
  let some r := affine y | return [[]]
  let le := l.minus r
  let ge := r.minus l
  match op, yes with
  | "<", true | ">=", false => return [[le.offset 1]]
  | ">", true | "<=", false => return [[ge.offset 1]]
  | "<=", true | ">", false => return [[le]]
  | ">=", true | "<", false => return [[ge]]
  | "==", true | "!=", false => return [[le,ge]]
  | "!=", true | "==", false => return [[le.offset 1],[ge.offset 1]]
  | _, _ => return [[]]

def regions (s : Space) := casesFor s.affine

def natural (s : Space) : List Form :=
  s.ids.zipIdx.filterMap fun (id,i) =>
    if s.signed.contains id then none else some ((s.axis i).mul (-1))

def activeVars (s : Space) : List Nat :=
  s.ids.zipIdx.filterMap fun (id,i) =>
    if id == "" then none else some i

private def literals : Val → List Int
  | .lit n => [n]
  | .op _ l r => literals l ++ literals r
  | .read _ i => literals i
  | .var _ => []

def constants (s : Space) : List Int :=
  let p := s.plan
  let values := p.guard :: (p.locals.map Prod.snd ++ p.paths.flatMap fun q =>
    q.values.map Prod.snd ++ q.tests.map Prod.fst)
  (0 :: 1 :: -1 :: (values.flatMap literals).flatMap fun x =>
    [x, -x, x-1, 1-x]).eraseDups.take 12

/-- Concatenate the affine changes of each local over every outgoing
    path. Eliminate columns by integer cross multiplication, carrying
    their linear combinations alongside. Any vanishing change yields
    an equation with the corresponding simultaneous initializer.
    A missing image excludes that coordinate, never the whole path. -/
def conserved (s : Space) : List Form := Id.run do
  let init := s.images s.plan.locals
  let paths := s.plan.paths.map fun p => s.images p.values
  let mut pivots : Array (Nat × List Int × Form) := #[]
  let mut out := []
  for j in [2:s.ids.length] do
    let axis := s.axis j
    let some after := paths.mapM (axis.subst ·) | continue
    let mut delta := after.flatMap fun a =>
      let d := a.minus axis
      d.bias :: d.coeffs
    let mut f := axis
    for (k,ds,g) in pivots do
      let a := delta[k]!
      if a == 0 then continue
      let b := ds[k]!
      let d : Int := Nat.gcd a.natAbs b.natAbs
      delta := delta.zipWith (fun x y => x * (b/d) - y * (a/d)) ds
      f := (f.mul (b/d)).minus (g.mul (a/d))
    let i := delta.findIdx (· != 0)
    if i < delta.length then
      pivots := pivots.push (i,delta,f)
    else
      let some origin := f.subst init | continue
      let row := f.minus origin
      if row.closed then continue
      let d : Int := (row.coeffs.foldl (fun n x => Nat.gcd n x.natAbs) row.bias.natAbs : Nat)
      let t : Form := ⟨row.coeffs.map (· / d),row.bias/d⟩
      if t.coeffs.all (·.natAbs ≤ 4096) && t.bias.natAbs ≤ 2147483648 then
        out := t.mul (-1) :: t :: out
  return out.reverse

/-- Enumerate by support size, position, and then integer weight. -/
def directions (s : Space) : List Form := Id.run do
  let vars := s.activeVars ++ (if s.observed then [s.ids.length] else [])
  let mut out := #[]
  for i in vars do
    if i ≥ 2 then
      for x in [1,-1] do out := out.push ((s.axis i).mul x)
  for i in vars do
    for j in vars do
      if i < j && j ≥ 2 then
        for (x,y) in [(1,1),(1,-1),(-1,1),(-1,-1),(2,-1),(-2,1),(1,-2),(-1,2)] do
          out := out.push (((s.axis i).mul x).plus ((s.axis j).mul y))
  for i in vars do
    for j in vars do
      for k in vars do
        if i < j && j < k then
          for x in [1,-1] do
            for y in [1,-1] do
              for z in [1,-1] do
                out := out.push ((((s.axis i).mul x).plus ((s.axis j).mul y)).plus ((s.axis k).mul z))
  -- Larger support is expensive. Generate signed subset sums and keep
  -- the directions orthogonal to all observed affine updates. This also
  -- detects balances between movers and stationary arguments.
  let changes := s.plan.paths.map fun p => s.images p.values
  let mut sums := #[s.lit 0]
  for i in vars do
    let e := s.axis i
    for f in sums do
      sums := (sums.push (f.plus e)).push (f.minus e)
  for f in sums do
    if (f.coeffs.filter (· != 0)).length > 3 &&
       changes.all (fun next => f.subst next == some f) then
      out := out.push f
  return out.toList

/-- Inverse of the positional layout for scalar coordinates. Only fixed
tokens and numeric positions enter the generated expressions. -/
def selectKey (p : Plan) (arg id : String) : String :=
  if p.scalarIds.length ≤ 1 then arg else "(" ++ arg ++ " " ++ toString (p.scalarIds.idxOf id) ++ ")"

def coordinate (s : Space) (id : String) (asInt : Bool := true) : Except String String := do
  let i := s.ids.idxOf id
  unless i < s.ids.length do throw "unknown scalar"
  let t := if i == 0 then "xs.length"
    else if i == 1 || s.plan.scalarIds.contains id then selectKey s.plan "key" id
    else "s" ++ String.join (List.replicate (i-1) ".2") ++
      (if i+1 == s.ids.length - (s.plan.scalarIds.length - 1) then "" else ".1")
  if !asInt && s.signed.contains id then return "(" ++ t ++ ".toNat)"
  return if asInt && !s.signed.contains id then "(↑" ++ t ++ " : Int)" else t

def expression (s : Space) (history : Array String) (asInt : Bool) : Val → Except String String
  | .var name => s.coordinate name asInt
  | .lit z => pure ("(" ++ toString z ++ ")")
  | .read ver i => do
    let some a := history[ver]? | throw "unavailable array version"
    return "(cell " ++ a ++ " " ++ (← s.expression history false i) ++ ")"
  | .op op l r => do
    if op == "/" then
      let z := "((" ++ (← s.expression history false l) ++ " : Nat) / " ++
        (← s.expression history false r) ++ ")"
      return if asInt then "(↑" ++ z ++ " : Int)" else z
    let sym ← match op with
      | "==" => pure "="
      | "!=" => pure "≠"
      | "<=" => pure "≤"
      | ">=" => pure "≥"
      | "<" | ">" | "+" | "-" | "*" => pure op
      | _ => throw "expression outside discovery grammar"
    return "(" ++ (← s.expression history asInt l) ++ " " ++ sym ++ " " ++ (← s.expression history asInt r) ++ ")"

end Space

structure Edge where
  branch : Nat
  guards : List Form
  next : List (Option Form)
  deriving Inhabited

end Theseus.Framework.Buffer.Discovery
