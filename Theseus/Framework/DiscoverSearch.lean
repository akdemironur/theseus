import Theseus.Framework.DiscoverDivision

/-! Bounded inductive strengthening and ranking search. The results of
    affine implication checks have no logical authority. Replay the entire
    proposal against the selected body, including edges abstracted away. -/
namespace Theseus.Framework.Buffer.Discovery

open Linear

structure Proposal where
  invariant : List Form
  rank : Form
  second : Option Form
  log : Array String
  deriving Inhabited

private def display (s : Space) (f : Form) :=
  f.showAs (["length","argument"] ++ (List.range s.plan.locals.length).map (fun j => "v" ++ toString j) ++ ["observation"])

private def immediate (hs : List Form) (f : Form) :=
  hs.any fun h => h.coeffs == f.coeffs && h.bias ≥ f.bias

/-- Failed affine implications in visit order. Indices refer to all edges,
    including those excluded by the current abstract assumptions. The
    step pool is the original hypothesis set for that round. -/
inductive Unproved where
  | entry (goal : Form)
  | step (round edge branch : Nat) (pool : List Form) (goal : Form)
  | exit (region : Nat) (pool : List Form) (goal : Form)
  deriving Inhabited, Repr

private structure Journal where
  notes : Array String
  capture : Option (Array Unproved)

private def Journal.push (j : Journal) (msg : String) : Journal :=
  { j with notes := j.notes.push msg }

private def Journal.observe (j : Journal) (hit : Unproved) : Journal :=
  { j with capture := j.capture.map (·.push hit) }

/-- Every retained row must hold on entry. During iteration remove a row
    if any abstract successor fails the implication test. Revisit all
    survivors with the weakened hypotheses. Failure here is inconclusive. -/
private def refineRows (s : Space) (domain : List Form) (edges : List Edge) (pool : List Form)
    (log : Journal) : Except String (List Form × Journal) := do
  let init := s.images s.plan.locals
  let fixed := domain ++ s.natural
  let mut keep := #[]
  let mut trace := log
  for f in pool do
    if immediate fixed f then
      trace := trace.push ("given " ++ display s f ++ " ≤ 0")
      continue
    if (f.subst init).any (fun t => entails (domain ++ [(s.axis 0).mul (-1)]) t) then
      keep := keep.push f
    else
      trace := (trace.observe (.entry f)).push ("entry unknown " ++ display s f ++ " ≤ 0")
  for round in [:pool.length+1] do
    let poolNow := keep.toList
    let facts := fixed ++ poolNow
    let live := edges.zipIdx.filter (fun (e,_) => !inconsistent (e.guards ++ facts))
    trace := trace.push s!"step {round} retained {keep.size} assumptions, {live.length}/{edges.length} possible edges"
    let mut next := #[]
    for f in keep do
      let mut ok := true
      for (e,i) in live do
        let hs := e.guards ++ facts
        if (f.subst e.next).any (entails hs ·) then continue
        trace := (trace.observe (.step round i e.branch poolNow f)).push
          s!"step {round} edge {i} on path {e.branch} unknown {display s f} ≤ 0"
        ok := false
        break
      if ok then next := next.push f
    if keep.size == next.size then
      -- Remove redundancy only by implication from the remaining rows.
      let mut basis := []
      let mut rows := keep.toList.reverse
      for _ in keep do
        let f :: tail := rows | throw "missing invariant row"
        rows := tail
        if entails (fixed ++ tail ++ basis) f then
          trace := trace.push ("redundant " ++ display s f ++ " ≤ 0")
        else basis := f :: basis
      for f in basis do trace := trace.push ("keep " ++ display s f ++ " ≤ 0")
      return (basis, trace)
    keep := next
  throw "row elimination budget exhausted"

private structure Descent where
  form : Form
  strict : List Nat
  weak : List Nat

private def classify (edges : List Edge) (facts : List Form) (f : Form) : Descent := Id.run do
  let mut strict := []
  let mut weak := []
  for (e,k) in edges.zipIdx do
    let some after := f.subst e.next | continue
    let hs := e.guards ++ facts
    let diff := after.minus f
    if entails hs (diff.offset 1) && entails hs ((f.mul (-1)).offset 1) then
      strict := k :: strict
    else if entails hs diff || entails hs after then weak := k :: weak
  return ⟨f,strict,weak⟩

/-- Search affine expressions clamped to natural numbers. Prefer a single
    strictly decreasing form. For a lexicographic pair the first must
    never increase and the second must fall on all remaining edges. -/
private def rank (s : Space) (edges : List Edge) (hs : List Form) (forms : List Form)
    (log : Array String) : Except (Array String) Proposal := do
  let fixed := s.natural ++ hs
  let mut trace := log
  -- A split guard can produce several edges for one source path.
  -- Preserve original indices when reporting the live subset.
  let mut numbered := []
  for (e,i) in edges.zipIdx do
    if inconsistent (e.guards ++ fixed) then
      trace := trace.push s!"edge {i} on path {e.branch} inconsistent in abstraction, replay required"
    else
      trace := trace.push s!"edge {i} on path {e.branch} requires descent"
      numbered := (e,i) :: numbered
  let (live,ids) := numbered.reverse.unzip
  let mut alternatives := #[]
  for f in forms do
    let d := classify live fixed f
    if d.strict.length == live.length then
      trace := trace.push ("natural rank " ++ display s f)
      return ⟨hs,f,none,trace⟩
    let missing := ids.zipIdx.filterMap fun (i,k) => if d.strict.contains k then none else some i
    trace := trace.push s!"no strict descent on edges {missing} for {display s f}"
    if !d.strict.isEmpty then alternatives := alternatives.push d
  for first in alternatives do
    if first.strict.length + first.weak.length != live.length then continue
    for last in alternatives do
      if first.weak.all (last.strict.contains ·) then
        trace := trace.push ("lexicographic rank " ++ display s first.form ++ ", " ++ display s last.form)
        return ⟨hs,first.form,some last.form,trace⟩
  throw (trace.push s!"no strict decrease found within {forms.length} natural and {alternatives.size}² paired candidates")

private def needs (s : Space) (fixed goals : List Form) : List (Form × List Form × Nat) :=
  (s.regions s.plan.guard false).zipIdx.flatMap fun (exit,i) =>
    goals.filterMap fun target =>
      if entails (exit ++ fixed) target then none else some (target,exit,i)

/-- Failure of an exit implication suggests earlier bounds by adding
    signed multiples of the exit inequalities. Each new row must still
    be inductive. Unknown exit implications remain mandatory proof goals. -/
private def strengthen (s : Space) (domain goals pool : List Form) (edges : List Edge)
    (basis : List Form) (log : Journal) : Except (Array String) (List Form × Journal) := do
  let fixed := s.natural ++ domain
  let missing := needs s (fixed ++ basis) goals
  if missing.isEmpty then return (basis, log.push s!"exit implied {goals.length} affine conditions")
  let mut next := []
  let mut trace := log
  for (goal,exit,i) in missing do
    trace := (trace.observe (.exit i basis goal)).push ("exit unknown " ++ display s goal ++ " ≤ 0")
    for e in exit do
      for k in ([0,1,-1,2,-2,3,-3,4,-4] ++ s.constants).eraseDups do
        let f := goal.minus (e.mul k)
        if !f.closed && !pool.contains f && !next.contains f && next.length < 64 then
          trace := trace.push ("try exit consequence " ++ display s f ++ " ≤ 0")
          next := f :: next
  let .ok (basis',notes) := refineRows s domain edges (basis ++ next.reverse) trace
    | throw (trace.notes.push "strengthening budget")
  let remaining := needs s (fixed ++ basis') goals
  let mut report := notes
  if report.capture.isSome then
    for (goal,_,i) in remaining do
      report := report.observe (.exit i basis' goal)
  return (basis',report.push s!"exit after strengthening, {remaining.length} abstract implications unresolved")

/-- When an affine expression never increases, its initial image is
    an upper bound. Subtraction can introduce several immutable inputs
    absent from the direction, even when no equality is conserved.
    Reject unknown changes and leave every proposal to the usual checks. -/
def Space.initialBounds (s : Space) (dirs : List Form) : List Form := Id.run do
  let init := s.images s.plan.locals
  let updates := s.plan.paths.map fun p => s.images p.values
  let mut bounds := []
  for f in dirs do
    -- Include a direction only once, without adding fixed coordinates.
    if (f.coeffs.zip init).zipIdx.any (fun ((k,start),i) =>
        k != 0 && start == some (s.axis i)) then continue
    let some start := f.subst init | continue
    let row := f.minus start
    if row.closed || bounds.contains row then continue
    let some after := updates.mapM (f.subst ·) | continue
    if after.all (fun t => t.coeffs == f.coeffs && t.bias ≤ f.bias) &&
        after.any (·.bias < f.bias) then
      bounds := row :: bounds
  return bounds.reverse

/-- Guard arithmetic also runs on the last, inactive test. For instance,
    `i + 1 < n` needs `i + 1` to fit even when `i ≤ n` is all that the
    small offsets imply. Try the two signed bounds for each arithmetic
    operand. They must survive entry and every edge like any other row. -/
private def Space.guardBounds (s : Space) : List Form := Id.run do
  let .op _ left right := s.plan.guard | return []
  let mut rows := []
  for operand in [left,right] do
    let .op .. := operand | continue
    let some f := s.affine operand | continue
    if f.closed then continue
    rows := rows ++ [f.offset (-2147483647), (f.mul (-1)).offset (-2147483648)]
  return rows.eraseDups

private def analyzeRows (s : Space) (domain goals : List Form) (capture : Bool) :
    Except (Array String) (List Form × List Form × List Edge × Journal) := do
  unless 0 < s.plan.locals.length && s.plan.locals.length ≤ 5 do
    throw #["discovery supports one to five integer locals"]
  let edges ← s.edges.mapError (fun e => #[e])
  let dirs := s.directions
  let trials := dirs.flatMap fun f => s.constants.map (f.offset ·)
  let balances := s.conserved.filter (!trials.contains ·)
  let known := trials ++ balances
  let initial := (s.initialBounds dirs).filter (!known.contains ·)
  let limits := initial ++ s.guardBounds.filter fun f => !known.contains f && !initial.contains f
  let pool := known ++ limits.take (4096 - known.length)
  let trace := #[s!"{dirs.length} directions, {pool.length} rows, {edges.length} abstract edges"]
  let trace := trace ++ (balances.map (fun f => "conserved candidate " ++ display s f ++ " ≤ 0")).toArray
  let trace := trace ++ ((pool.drop known.length).map fun f =>
    (if initial.contains f then "initial bound " else "guard bound ") ++ display s f ++ " ≤ 0").toArray
  let trace := if known.length + limits.length > 4096 && !limits.isEmpty then
    trace.push "additional bounds truncated by 4096-row limit" else trace
  if pool.length > 4096 then throw (trace.push "more than 4096 affine trials")
  let .ok (basis,log) := refineRows s domain edges pool ⟨trace, if capture then some #[] else none⟩
    | throw #["candidate elimination budget exceeded"]
  let (basis,notes) ← strengthen s domain goals pool edges basis log
  return (basis,dirs,edges,notes)

/-- Observe the actual implication attempts before ranking. Ordinary
    proposals never retain this journal or consult the observations. -/
def unprovedRows (s : Space) (domain goals : List Form) :
    Except (Array String) (Array Unproved) := do
  let (_,_,_,journal) ← analyzeRows s domain goals true
  return journal.capture.getD #[]

def suggest (s : Space) (domain goals : List Form := []) : Except (Array String) Proposal := do
  let (basis,dirs,edges,journal) ← analyzeRows s domain goals false
  let notes := journal.notes
  let forms := dirs.flatMap fun f => (0 :: 1 :: s.constants).eraseDups.map (f.offset ·)
  match rank s edges (domain ++ basis) forms notes with
  | .ok proposal => return {proposal with invariant := basis}
  | .error trace => throw trace

end Theseus.Framework.Buffer.Discovery
