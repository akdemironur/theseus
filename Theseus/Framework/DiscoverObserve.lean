import Theseus.Framework.DiscoverRegion

/-! Lift an observation to a contiguous part of an input. Direction is
    determined by arithmetic entry and exit constraints. This construction
    knows nothing about the meaning of a particular scalar result. -/
namespace Theseus.Framework.Buffer.Discovery
open Linear Mutable

/-- Try the head of each nonempty group before spending
the remaining budget in source order. With at most three groups, even
conditional strengthening leaves one slot for the unstrengthened head. -/
def replayOrder {α : Type} [BEq α] (groups : List (List (List α))) (conditions : List α := []) :
    List (List α) :=
  let first := groups.filterMap (·.head?)
  let order := (first ++ groups.flatten).eraseDups
  let strengthened := if conditions.isEmpty then [] else
    (order.take 3).map (conditions ++ ·)
  (strengthened ++ order).eraseDups.take 4

def Space.observations (s : Space) (domain : List Form) (p : Proposal)
    (scalar : Option String := none) :
    Except String (List String) := do
  let some ret := s.plan.ret | return []
  let v ← s.expression #["s.1"] true ret
  let initial := s.images s.plan.locals
  let known := domain ++ [(s.axis 0).mul (-1)]
  let hs := s.natural ++ domain ++ p.invariant
  let ends := s.regions s.plan.guard false
  let n := s.axis 0
  let mut out := []
  for (id,j) in s.ids.zipIdx do
    if j < 2 || s.signed.contains id then continue
    let idx := s.axis j
    let some start := idx.subst initial | continue
    -- A fixed input slice cannot explain a changing return expression.
    if scalar.isSome then
      if let some result := s.affine ret then
        if s.plan.paths.any (fun path =>
          let imgs := s.images path.values
          idx.subst imgs == some idx && (result.subst imgs).any (· != result)) then continue
    let i ← s.coordinate id false
    let make := fun (op : String) =>
      let slice := "(xs." ++ op ++ " " ++ i ++ ") key"
      match scalar with
      | some name => v ++ " = " ++ name ++ " " ++ slice
      | none => "result " ++ slice ++ " (s.1." ++ op ++ " " ++ i ++ ") (.num " ++ v ++ ")"
    if entails known start && ends.all (fun e => entails (hs ++ e) (n.minus idx)) then
      out := make "take" :: out
    if entails known (n.minus start) && ends.all (fun e => entails (hs ++ e) idx) then
      out := make "drop" :: out
  return out.reverse

/-- Try shifted specifications at each possible unsigned boundary with
    every other local. A scalar which changes while the boundary is
    stationary cannot in general be a function of that boundary. -/
def Space.boundaryFacts (s : Space) (domain : List Form) (p : Proposal)
    (functions : List String) : Except String (List String) := do
  if functions.isEmpty then return []
  let known := domain ++ [(s.axis 0).mul (-1)]
  let hs := s.natural ++ domain ++ p.invariant
  let initial := s.images s.plan.locals
  let mut terms := #[]
  for (id,j) in s.ids.zipIdx do
    if j < 2 || s.signed.contains id then continue
    let idx := s.axis j
    let some start := idx.subst initial | continue
    if !entails known start then continue
    unless (s.regions s.plan.guard false).all (fun e =>
        entails (hs ++ e) ((s.axis 0).minus idx)) do continue
    for (other,_) in s.plan.locals do
      if other == id then continue
      if s.plan.paths.any (fun path =>
        idx.subst (s.images path.values) == some idx &&
        path.values.lookup other != some (.var other)) then continue
      let target ← s.coordinate other
      let cursor ← s.coordinate id false
      for name in functions do
        terms := terms.push (target ++ " = " ++ name ++ " xs key " ++ cursor)
  return terms.toList

/-- Record the use of the whole postcondition at its source, before
strengthening, combining or ordering proposals. -/
structure Fact where
  text : String
  observation : Bool := false
  deriving BEq

private def facts (xs : List String) : List Fact := xs.map fun text => { text }

/-- Candidate enumeration is pure. Only replay elaborates a proof. -/
def Space.candidates (s : Space) (q : Query) (p : Proposal)
    (projected returned reductions shifted : List String) : Except String (List (List Fact)) := do
  let regions ← s.proposeRegions q.domain p projected
  let base := if q.permutation then ["s.1.Perm xs"] else []
  let plain := regions.map fun xs => facts (base ++ xs)
  let slices ← match reductions.head? with
    | some name => s.observations q.domain p (some name)
    | none => pure []
  let prepend := fun (terms : List Fact) (group : List (List Fact)) =>
    group.flatMap fun extra => terms.map (· :: extra)
  -- Other conjuncts may fail on prefixes, so retain the isolated equation.
  let whole ← if q.result.isEmpty && s.plan.paths.all (·.writes.isEmpty) then
      s.observations q.domain p
    else pure []
  let groups := [whole.map (fun o => [⟨o,true⟩]), prepend (facts slices) plain, plain]
  let terms := facts (← s.boundaryFacts q.domain p shifted)
  let cuts := (← s.resultRegions q.domain returned).map facts
  let combos := groups.map fun group =>
    (prepend terms group ++ group).flatMap fun extra => cuts.map (extra ++ ·)
  return replayOrder combos (facts (← s.implications q.domain p))

end Theseus.Framework.Buffer.Discovery
