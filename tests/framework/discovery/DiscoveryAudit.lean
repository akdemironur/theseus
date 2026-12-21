import Theseus.Framework.Discover
import tests.framework.PackageScope

/-! Review compiled provider terms. The reviewer uses expected inputs, not
    the proposal data or the search procedure. Counts concern proof DAGs. -/
namespace DiscoveryAudit

open Lean Theseus Framework Framework.Buffer Framework.Buffer.Mutable Theseus.Tests

/-- Expected facts for one concrete command. The source module defines
    program. The provider module defines ns.correct. State the independent
    contract at the use site, including the argument order and write set.
    The boolean fields select a paired rank and an integer return. -/
structure Provider where
  ns : Name
  provider : Name
  source : Name
  program : Name
  key : String
  locals : Nat
  slots : Nat
  writes : Nat
  pairRank : Bool
  integer : Bool
  guardOp : String
  step : List Name
  exit : List Name := []
  need : List Name := []

private def value (env : Environment) (n : Name) : CoreM Lean.Expr := do
  let some (.defnInfo d) := env.checked.get.find? n | throwError "expected definition {n}"
  return d.value.consumeMData

private def number (e : Lean.Expr) : Option Nat :=
  if e.isAppOfArity ``OfNat.ofNat 3 then e.appFn!.appArg!.rawNatLit? else e.rawNatLit?

private def binders (e : Lean.Expr) (n : Nat) : CoreM Lean.Expr := do
  let mut body := e.consumeMData
  for _ in [:n] do
    unless body.isLambda do throwError "missing lambda"
    body := body.bindingBody!.consumeMData
  return body

private def requireIn (head : Name) (part : String) (e : Lean.Expr) (laws : List Name) : CoreM Unit := do
  let used := e.getUsedConstants
  for law in laws do
    unless used.contains law do throwError "{head} missing {law} in {part}"

private def callback (e : Lean.Expr) (n : Nat) : CoreM Lean.Expr := do
  let mut cur := e.consumeMData
  while cur.isAppOf ``id || cur.isAppOf ``Eq.mpr || cur.isAppOf ``Eq.mp do
    cur := cur.appArg!.consumeMData
  cur ← binders cur n
  while cur.isLet do cur := cur.letBody!.consumeMData
  return cur

/-- The compiled comparison lemma may reverse operands by conversion.
    Check the operator on the actual test separately. -/
private def guard (r : Provider) (test proof : Lean.Expr) : CoreM Unit := do
  unless test.isAppOfArity ``Theseus.Expr.binary 4 && test.getAppArgs[1]! == mkStrLit r.guardOp do
    throwError "{r.ns} expected source guard {r.guardOp}"
  let rule ← match r.guardOp with
    | "<" | ">" => pure ``Scalar.greater
    | "<=" | ">=" => pure ``Scalar.atMost
    | "!=" => pure ``Scalar.different
    | "==" => pure ``Scalar.equal
    | _ => throwError "{r.ns} unsupported guard"
  let read ← callback proof 2
  unless read.isAppOf ``Read.binary && read.appArg!.isAppOf rule do
    throwError "{r.ns} missing live guard read via {rule}, found {read.getAppFn.constName?}"
  requireIn r.ns "guard" read [``Read.localVar]

/-- Check that the public statement uses the actual postcondition with
    unchanged binders and the frame over the declared write set. -/
private def statement (env : Environment) (r : Provider) : CoreM Unit := do
  let ns := r.ns
  let selected ← value env (ns ++ `selected)
  let query := mkApp2 (mkConst ``Framework.definition) (mkConst r.program) (mkStrLit r.key)
  unless selected.isAppOf ``Framework.checked && selected.appFn!.appArg! == query do
    throwError "{ns} wrong definition query"
  let layout ← value env (ns ++ `layout)
  unless layout.isAppOf ``Scalar.layoutOf && layout.appFn!.appArg!.isConstOf (ns ++ `selected) do
    throwError "{ns} detached argument layout"
  let spec ← value env (ns ++ `spec)
  unless spec.isAppOfArity ``Mutable.Contract 6 do throwError "{ns} not a mutable contract"
  let a := spec.getAppArgs
  unless a[0]!.isConstOf r.program && a[1]! == mkStrLit r.key && a[2]!.isConstOf (ns ++ `layout) &&
      a[3]!.isConstOf (ns ++ `allowed) && number a[4]! == some r.slots do
    throwError "{ns} changed target, layout, precondition or cost"
  let args := #[mkBVar 3, mkBVar 2, mkBVar 1, mkBVar 0]
  let outside := mkAppN (mkConst ``Mutable.outside) (#[mkConst (ns ++ `writes)] ++ args.extract 0 3)
  let post := mkAppN (mkConst (ns ++ `result)) args
  unless (← binders a[5]! 4) == mkApp2 (mkConst ``And) outside post do
    throwError "{ns} changed frame or result"

private def annotation (env : Environment) (r : Provider) : CoreM Lean.Expr := do
  let ns := r.ns
  let body ← binders (← value env (ns ++ `inferred)) 2
  unless body.isAppOfArity ``Buffer.Discovery.mk 9 do throwError "{ns} missing discovery fields"
  let args := body.getAppArgs
  let valid ← binders args[2]! 1
  let slots ← binders args[3]! 1
  let data ← binders args[5]! 1
  let active ← binders args[6]! 1
  let rank ← binders args[8]! 1
  unless valid.isAppOf ``And && valid.appArg!.isAppOf ``And && number slots == some r.slots &&
      data.isAppOf ``Prod.fst && data.appArg! == mkBVar 0 && active.hasLooseBVars do
    throwError "{ns} expected current data, active test and fixed slot count"
  let frame := mkApp4 (mkConst ``Mutable.outside) (mkConst (ns ++ `writes)) (mkBVar 2) (mkBVar 1) data
  unless valid.appArg!.appFn!.appArg! == frame do throwError "{ns} unexpected write domain"
  let rankOK := if r.pairRank then rank.isAppOf ``Prod.mk &&
      rank.appFn!.appArg!.isAppOf ``Int.toNat && rank.appArg!.isAppOf ``Int.toNat
    else rank.isAppOf ``Int.toNat
  unless rankOK do throwError "{ns} wrong natural or paired rank shape"
  return args[1]!

private abbrev natWF : WellFoundedRelation Nat := inferInstance
private abbrev pairWF : WellFoundedRelation (Nat × Nat) := inferInstance

private def checkRank (env : Environment) (r : Provider) (ty inst step : Lean.Expr) : CoreM Unit := do
  let expected ← value env (if r.pairRank then ``pairWF else ``natWF)
  let nat := mkConst ``Nat
  let β := if r.pairRank then mkApp2 (mkConst ``Prod [.zero,.zero]) nat nat else nat
  unless ty == β && expected.isAppOf ``inferInstance && inst == expected.appArg! do
    throwError "{r.ns} wrong well-founded relation"
  let used := step.getUsedConstants
  unless used.contains ``Discovery.natRank == !r.pairRank && used.contains ``Discovery.lexRank == r.pairRank do
    throwError "{r.ns} wrong descent proof"

/-- Substitute distinct markers for outer binders to check permissions
    even beneath branch binders. No marker is added to the environment. -/
private def permissions (r : Provider) (body : Lean.Expr) (depth : Nat) : CoreM Unit := do
  let markers := (Array.range depth).map (fun i => mkFVar ⟨.num `input i⟩)
  let expected := mkApp2 (mkConst (r.ns ++ `writes)) markers[1]! markers[2]!
  let found ← IO.mkRef 0
  (body.instantiateRev markers).forEach fun e => do
    if e.isAppOfArity ``checkedWrite 24 then
      unless e.getAppArgs[16]! == expected do throwError "{r.ns} changed write permission"
      found.modify (· + 1)
  unless (← found.get) == r.writes do
    throwError "{r.ns} expected {r.writes} checked writes, found {← found.get}"

/-- Only the operational callback counts. Follow the actual initialization
    chain to the discovered loop, never auxiliary values of outer lets. -/
private def spine (env : Environment) (r : Provider) : CoreM Unit := do
  let ns := r.ns
  let some (.thmInfo thm) := env.checked.get.find? (ns ++ `correct)
    | throwError "missing theorem in {ns}"
  let proof := thm.value.consumeMData
  unless thm.type.isConstOf (ns ++ `spec) && proof.isAppOf ``Mutable.implement &&
      proof.getAppArgs.any (·.isConstOf (ns ++ `selected)) do
    throwError "{ns} bypassed selected implementation"
  let mut cur ← binders proof.appArg! 6
  let mut depth := 6
  while cur.isLet do
    cur := cur.letBody!.consumeMData
    depth := depth + 1
  for _ in [:3] do
    unless cur.isAppOf ``And.intro do throwError "{ns} expected implementation obligations"
    cur := cur.appArg!.consumeMData
  let mut seen := 0
  for _ in [:32] do
    if cur.isAppOf ``Runs.discover then
      let a := cur.getAppArgs
      unless a.size == 21 do throwError "{ns} changed loop interface"
      let ann := a[a.size-9]!.consumeMData
      unless seen == r.locals && ann == mkApp2 (mkConst (ns ++ `inferred)) (mkBVar (depth-2)) (mkBVar (depth-3)) do
        throwError "{ns} expected its inferred loop on the incoming array and key"
      let step := a[a.size-2]!
      let ty ← annotation env r
      checkRank env r ty a[a.size-10]! step
      guard r a[6]! a[a.size-3]!
      let live ← callback step 3
      unless live.getAppFn.constName?.any (fun n => (``Buffer.Runs).isPrefixOf n || n == ``checkedWrite) do
        throwError "{ns} missing operational body, found {live.getAppFn.constName?}"
      requireIn ns "loop body" step r.step
      permissions r step depth
      let ret := if r.integer then ``Mutable.Runs.returnInt else ``Mutable.Runs.returnVoid
      let last ← callback a.back! 3
      unless last.isAppOf ret do throwError "{ns} expected live {ret}, found {last.getAppFn.constName?}"
      requireIn ns "loop exit" last r.exit
      return
    if cur.isAppOf ``Runs.localInt then seen := seen + 1
    else unless cur.isAppOf ``Runs.sequence do
      throwError "{ns} unexpected instruction before loop {cur.getAppFn.constName?}"
    cur := cur.appArg!.consumeMData
  throwError "{ns} missing loop"

/-- Search code is available during elaboration only. Check reachable
    declarations by module, including private helpers with generated names.
    DiscoverCut and DiscoverObserve also contain semantic theorems. -/
private def noSearch (env : Environment) (roots : List Name) : CoreM Unit := do
  let banned := [`Theseus.Framework.Discover, `Theseus.Framework.DiscoverFM,
    `Theseus.Framework.DiscoverQuery, `Theseus.Framework.DiscoverSearch, `Theseus.Framework.DiscoverSpace,
    `Theseus.Framework.DiscoverPaths, `Theseus.Framework.DiscoverResidue, `Theseus.Framework.DiscoverRegion,
    `Theseus.Framework.DiscoverDivision, `Theseus.Framework.DiscoverRender,
    `Theseus.Framework.DiscoverPost, `Theseus.Framework.MutableFlow]
  let mut seen : NameSet := {}
  let mut todo := roots
  while let name :: rest := todo do
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some idx := env.getModuleIdxFor? name | throwError "unknown owner {name}"
    let owner := env.header.moduleNames[idx.toNat]!
    if banned.contains owner ||
        (owner == `Theseus.Framework.DiscoverCut && !(``Discovery.cutAlign).isPrefixOf name) ||
        (owner == `Theseus.Framework.DiscoverObserve && !(``Discovery.dropPrevious).isPrefixOf name) then
      throwError "provider depends on {name} from {owner}"
    let some info := env.checked.get.find? name | throwError "missing {name}"
    let mut deps := info.type.getUsedConstants.toList
    if let some term := info.value? (allowOpaque := true) then deps := term.getUsedConstants.toList ++ deps
    if let .inductInfo i := info then deps := i.ctors ++ deps
    for n in deps do
      if roots.contains n then throwError "{name} uses a peer provider {n}"
    todo := deps ++ todo

private def blocked := [`Theseus.Applications, `Theseus.Library, `Theseus.run, `Theseus.initial_sound,
  `Theseus.outcomes, `Theseus.OutcomeOf, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler,
  `Theseus.Framework.Pure.Hints, `Theseus.Framework.Separation.Hints, ``Runs.loop, ``Runs.annotate,
  ``Scalar.implement, ``Buffer.implement, ``Scalar.Run.loop]

def checkProvider (env : Environment) (r : Provider) : CoreM Unit := do
  let ns := r.ns
  let root := ns ++ `correct
  let names := [`selected, `layout, `allowed, `writes, `result, `spec, `inferred, `correct].map (ns ++ ·)
  for n in r.program :: names do
    let some idx := env.getModuleIdxFor? n | throwError "missing {n}"
    let expected := if n == r.program then r.source else r.provider
    unless env.header.moduleNames[idx.toNat]! == expected do throwError "wrong module for {n}"
    unless n == root do discard (value env n)
  statement env r
  spine env r
  let denied := if r.integer then ``Mutable.Runs.returnVoid else ``Mutable.Runs.returnInt
  let noWrite := if r.writes == 0 then [``Mutable.checkedWrite, ``Runs.write] else []
  let write := if r.writes > 0 then [``Mutable.checkedWrite, ``Within, ``Runs.write,
    ``Frame.write, ``Logic.Indexed.slice.update] else []
  let common := [``Framework.definition, ``Framework.checked, ``Scalar.layoutOf, ``Mutable.implement,
    ``wp_call_args, ``call_args_order, ``Mutable.invoke, ``Scalar.bindAll, ``Mutable.Body.finish,
    ``Runs.discover, ``WellFounded.induction, ``InvImage.wf, ``WellFoundedRelation.wf, ``Logic.To.choose,
    ``Logic.Exec.skip, ``Runs.localInt, ``Frame.restore, ``Frame.visible, ``Holds.values]
  checkPass env [root] (denied :: blocked ++ noWrite) (r.program :: names ++ common ++ write ++ r.need)
  let axioms ← collectAxioms root
  let approved := [``propext, ``Classical.choice, ``Quot.sound]
  unless axioms.size == approved.length && approved.all axioms.contains do
    throwError "{root} unexpected axioms {axioms}"
  logInfo s!"{root} checked discovery loop, rank, permissions and axioms {axioms.toList}"

def checkProviders (requests : List Provider) : CoreM Unit := do
  let env ← getEnv
  let apps := (requests.map (·.provider)).eraseDups
  let sources := (requests.map (·.source)).eraseDups
  unless (requests.map (·.ns)).Nodup do throwError "duplicate provider"
  checkScope env (`DiscoveryAudit :: apps ++ sources)
  for mod in [`Theseus.Framework.PureHints, `Theseus.Framework.SeparationHints,
      `Theseus.Framework.ScalarInfer, `Theseus.Framework.InvokePlan] do
    if env.header.moduleNames.contains mod then throwError "unexpected import {mod}"
  for r in requests do
    for (mod, expected) in [(r.source, [`Theseus.Syntax]), (r.provider, [`Theseus.Framework.Discover, r.source])] do
      let some idx := env.header.moduleNames.idxOf? mod | throwError "missing {mod}"
      let imports := (env.header.moduleData[idx]!.imports.map (·.module)).toList
      unless imports.filter (· != `Init) == expected do throwError "{mod} imports {imports}"
  for mod in apps do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "missing {mod}"
    for decl in env.header.moduleData[idx]!.constants do
      if let some term := decl.value? (allowOpaque := true) then
        if term.getUsedConstants.contains ``Runs.write then throwError "{decl.name} bypasses checked writes"
  checkParts env (apps ++ sources) blocked []
  noSearch env (requests.map (·.ns ++ `correct))
  for r in requests do checkProvider env r

end DiscoveryAudit
