import Theseus.Framework.RegionZones
import Theseus.Framework.RegionOrigins

/-! Learn universal facts about a single unknown element by propagation
    on a finite graph. Vertices are ordered intervals. An edge says the
    value may move from one interval to another. Its labels hold whenever
    that transfer takes place. Eliminate any fact an edge cannot supply. -/
namespace Theseus.Framework.Buffer.Discovery.Region
open Mutable.Flow Linear

structure Transfer where
  branch : Nat
  src : Option Nat
  dst : Nat
  given : List String
  deriving Inhabited, Repr

private def forcedZero (hs : List Form) (d : Form) : Bool :=
  entails hs d && entails hs (d.mul (-1))

/-- A failed proof of disjointness keeps the transfer. A failed proof
    of aliasing with a comparison keeps the value unconstrained. -/
private def connect (s : Space) (hs : List Form) (cells : List Zone)
    (edge : Edge) (tests : List Tested) (o : Origin) (dst : Nat) (after : Zone) :
    List Transfer := Id.run do
  let state := hs ++ edge.guards ++ after.bounds (index s) ++
    o.equal.flatMap (fun d => [d,d.mul (-1)])
  if inconsistent state then return []
  let some src := o.source | return [⟨edge.branch,none,dst,[]⟩]
  let mut out := []
  for (z,i) in cells.zipIdx do
    let facts := state ++ z.bounds src
    if inconsistent facts || o.different.any (forcedZero facts) then continue
    let forced := tests.filter fun t => forcedZero facts (src.minus (embed t.index))
    out := ⟨edge.branch,some i,dst,forced.map Tested.label⟩ :: out
  return out.reverse

def transfers (s : Space) (hs : List Form) (cells : List Zone) : Except String (List Transfer) := do
  let mut graph := []
  let mut work := 0
  for e in ← s.edges do
    let some path := s.plan.paths[e.branch]? | throw "missing branch"
    unless e.guards.all (·.coeffs.length ≤ s.width) &&
        e.next.all (fun x => x.all (·.coeffs.length ≤ s.width)) do
      throw "cell graph excludes extra arithmetic columns"
    let constraints := tests s path
    let sources ← origins s path
    work := work + sources.length * cells.length * cells.length
    if work > 1024 then throw "cell graph exceeds 1024 transfer checks"
    for (z,i) in cells.zipIdx do
      let some post := z.after e.next | throw "missing zone boundary after assignment"
      for o in sources do
        graph := graph ++ connect s hs cells e constraints o i post
  return graph

structure Result where
  assertions : List String := []
  log : Array String := #[]
  deriving Inhabited

/-- Every step intersects old facts with what every incoming transfer
    can guarantee. One deletion per changing pass suffices for the bound. -/
def propagate (initial : Array (List String)) (graph : List Transfer) :
    Except String (Array (List String) × Array String) := do
  let mut labels := initial
  let mut trace := #[s!"entry labels {initial}"]
  let fuel := initial.foldl (fun n l => n + l.length) 1
  for pass in [:fuel] do
    let old := labels
    for e in graph do
      let fromCell := (e.src.bind (fun i => old[i]?)).getD []
      let before := labels[e.dst]!
      let keep := before.filter fun tag => e.given.contains tag || fromCell.contains tag
      if before != keep then
        let gone := before.filter (!keep.contains ·)
        trace := trace.push s!"pass {pass} edge {repr e} dropped {gone}"
        labels := labels.set! e.dst keep
    if old == labels then return (labels,trace.push s!"stable labels {labels}")
  throw "cell graph elimination budget"

def learn (s : Space) (domain : List Form) (p : Proposal) : Except String Result := do
  let pool := (s.plan.paths.flatMap fun q => (tests s q).map Tested.label).eraseDups
  if pool.isEmpty then return {}
  if pool.length > 32 then throw "cell graph exceeds 32 comparison labels"
  let hs := s.natural ++ domain ++ p.invariant
  let cells ← zones s hs
  let start := s.images s.plan.locals
  let mut init := #[]
  for z in cells do
    let some atEntry := z.after start | throw "missing zone initializer"
    let empty := entails ((s.axis 0).mul (-1) :: domain) (atEntry.hi.form.minus atEntry.lo.form)
    init := init.push (if empty then pool else [])
  let graph ← transfers s hs cells
  let (labels,steps) ← propagate init graph
  let mut assertions := []
  for (z,l) in cells.zip labels.toList do
    if l.isEmpty then continue
    assertions := assertions ++ ["Each s.1 (fun j v => " ++ z.lo.text ++ " ≤ j → j < " ++
      z.hi.text ++ " → " ++ String.intercalate " ∧ " l ++ ")"]
  let log := #[s!"zones {cells.map Zone.name}",s!"labels {pool}",s!"transfers {repr graph}"]
  return ⟨assertions,log ++ steps⟩

end Theseus.Framework.Buffer.Discovery.Region
