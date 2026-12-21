import Std.Data.HashMap.Basic

/-! Deterministic proposal filter for integer affine implications.
    Callers must reconstruct proofs independently of the filter. -/
namespace Theseus.Framework.Buffer.Discovery.Linear

/-- The dot product of coefficients and integer variables, plus bias,
    is at most zero. Missing trailing coefficients are zero. -/
structure Form where
  coeffs : List Int
  bias : Int
  deriving BEq, Repr, Inhabited, Hashable

private structure Row where
  lhs : Array Int
  bias : Int
  deriving Inhabited

/-- Keep insertion order for traversal. The hash table only serves lookups. -/
private structure Table where
  rows : Array Row := #[]
  index : Std.HashMap (Array Int) Nat := {}

private def Table.push (t : Table) (r : Row) : Table :=
  ⟨t.rows.push r, t.index.insert r.lhs t.rows.size⟩

private inductive Stop where
  | contradiction
  | exhausted

/-- The coefficient sum is divisible by g. Round the bias upwards after
    division, including for negative biases. A larger bias is stronger. -/
private def Table.add (t : Table) (a : Array Int) (b : Int) (limit : Nat) :
    Except Stop Table := do
  let mut g := 0
  for x in a do
    if g != 1 then g := Nat.gcd g x.natAbs
  if g == 0 then
    if b > 0 then throw .contradiction
    return t
  let lhs := if g == 1 then a else a.map (· / (g : Int))
  let bias := if g == 1 then b else -((-b) / (g : Int))
  let old := t.index[lhs]?
  if let some i := old then
    if t.rows[i]!.bias ≥ bias then return t
  if let some i := t.index[lhs.map (fun x => -x)]? then
    if t.rows[i]!.bias + bias > 0 then throw .contradiction
  if let some i := old then
    return {t with rows := t.rows.set! i ⟨lhs,bias⟩}
  if t.rows.size ≥ limit then throw .exhausted
  return t.push ⟨lhs,bias⟩

/-- Minimize estimated rows after projection, then pair count, then index.
    A variable constrained from just one side needs no new rows. -/
private def pivot (t : Table) (width : Nat) : Option (Nat × Nat) := Id.run do
  let mut pos := Array.replicate width 0
  let mut neg := Array.replicate width 0
  for r in t.rows do
    for j in [:width] do
      if r.lhs[j]! > 0 then pos := pos.set! j (pos[j]! + 1)
      if r.lhs[j]! < 0 then neg := neg.set! j (neg[j]! + 1)
  let mut best := none
  let mut score := t.rows.size * t.rows.size + 1
  let mut work := 0
  for j in [:width] do
    let p := pos[j]!
    let n := neg[j]!
    if p + n == 0 then continue
    let pairs := p * n
    let projected := t.rows.size - p - n + pairs
    if projected < score || (projected == score && pairs < work) then
      best := some (j, pairs)
      score := projected
      work := pairs
  return best

private def project (t : Table) (j limit : Nat) : Except Stop Table := do
  let mut next : Table := {}
  let mut pos := #[]
  let mut neg := #[]
  for r in t.rows do
    if r.lhs[j]! > 0 then pos := pos.push r
    else if r.lhs[j]! < 0 then neg := neg.push r
    -- This subset is already normalized and has unique left sides.
    else next := next.push r
  for p in pos do
    for n in neg do
      -- Multiply by positive coprime weights to cancel coordinate j.
      let x := p.lhs[j]!
      let y := -n.lhs[j]!
      let d := Nat.gcd x.natAbs y.natAbs
      let u := y / (d : Int)
      let v := x / (d : Int)
      let a := Array.zipWith (fun l r => u*l + v*r) p.lhs n.lhs
      next ← next.add a (u*p.bias + v*n.bias) limit
  return next

private def eliminate (facts : List Form) (limit : Nat) : Except Stop Unit := do
  let width := facts.foldl (fun w f => max w f.coeffs.length) 0
  if width > limit then throw .exhausted
  let mut t : Table := {}
  for f in facts do
    let a := f.coeffs.toArray
    t ← t.add (a ++ Array.replicate (width - a.size) 0) f.bias limit
  let mut remaining := limit
  for _ in [:width] do
    if t.rows.size < 2 then return ()
    let some (j, pairs) := pivot t width | return ()
    if pairs > remaining then throw .exhausted
    remaining := remaining - pairs
    if pairs > 0 && t.rows.any (fun r =>
        r.bias.natAbs > 2^2048 || r.lhs.any (fun x => x.natAbs > 2^2048)) then
      throw .exhausted
    t ← project t j limit

/-- True only on contradiction. False includes unknown. The limit caps
    dimensions, distinct live rows and the cumulative number of pairs.
    Before multiplying rows we also cap the magnitude of their entries. -/
def inconsistent (facts : List Form) (limit : Nat := 512) : Bool :=
  match eliminate facts limit with
  | .error .contradiction => true
  | _ => false

/-- Over the integers the negation of f ≤ 0 is 1 - f ≤ 0. -/
def entails (facts : List Form) (goal : Form) (limit : Nat := 512) : Bool :=
  (goal.bias ≤ 0 && goal.coeffs.all (· == 0)) ||
  facts.any (fun h => h.bias ≥ goal.bias && h.coeffs == goal.coeffs) ||
  inconsistent (⟨goal.coeffs.map (fun x => -x), 1 - goal.bias⟩ :: facts) limit

end Theseus.Framework.Buffer.Discovery.Linear
