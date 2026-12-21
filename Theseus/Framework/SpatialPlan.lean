import Theseus.Framework.SpatialMode
import Theseus.Framework.Store
import Theseus.Framework.ResourceLaws
import Theseus.Framework.Occurrence
import Lean.Util.CollectAxioms

/-! Structural extraction plans. A leaf has a stable origin in the input
tree and a possibly different path through the unconsumed remainder.
The planner only proposes a recipe. Replay builds a Take derivation and
checks its type before assigning the original goal. -/
namespace Theseus.Framework

open Iris Iris.BI Logic
local bi (IProp CppGF)

theorem Take.regroup {P Q R F : Assertion} (h : Take P R F) (k : Take R Q iprop(emp)) :
    Take P Q F := h.after k.finish

open Logic.Indexed in
theorem ResourceLaw.applyStore {γ : GName} {p : Program} {i : Info} {l r : Expr}
    {a : Addr} {m : Memory} {P F : Assertion} {Q : Ensures} {g : Nat} {n v : Int}
    (rhs : Eval p r m (.num v) m) (lhs : Eval p l m (.loc a) m)
    (extract : Take P (integer γ a g n) F)
    (restore : ∀ e out word, iprop((⌜e = .value (.loc a) ∧
      m.write (.loc a) (.num v) = .ok out ∧ word = []⌝ ∗ integer γ a g v) ∗ F ⊢ Q e out word)) :
    Expression γ p (.binary i "=" l r) m P Q := by
  intro k vs
  apply Checked.close (storeChecked (γ := γ) (g := g) (n := n) (i := i) rhs lhs) extract
  intro e out word y effect
  obtain ⟨exit,rfl⟩ := effect.possible
  apply BIBase.Entails.trans _ (restore e out word)
  exact sep_mono_left (sep_intro_emp_valid_left (pure_intro ⟨exit,effect.step,effect.observed⟩) .rfl)

namespace SpatialPlan
open Lean Meta Elab Tactic

private abbrev TermExpr := Lean.Expr

/-- The empty constructor denotes the remainder of a consumed leaf.
    An explicit emp in the input is still an occurrence. -/
inductive Supply where
  | empty
  | atom (id : Occurrence) (value : TermExpr)
  | sep (op : TermExpr) (left right : Supply)

private def children (e : TermExpr) : Option (TermExpr × TermExpr) := do
  let_expr BIBase.sep _ _ x y := e | none
  return (x,y)

private def supply (origin : Occurrence) (e : TermExpr) (depth : Nat) : MetaM Supply := do
  let n+1 := depth | throwError "resource tree depth limit"
  if let some (l,r) := children e then
    return .sep e.appFn!.appFn! (← supply (origin.child 0) l n) (← supply (origin.child 1) r n)
  return .atom origin e

noncomputable abbrev unitAssertion : Assertion := iprop(emp)

def Supply.term : Supply → TermExpr
  | .empty => mkConst ``unitAssertion
  | .atom _ e => e
  | .sep op a b => mkApp2 op a.term b.term

def Supply.spent : Supply → Bool
  | .empty => true
  | _ => false

structure Leaf where
  id : Occurrence
  path : List Bool
  value : TermExpr

private def leaves (path : List Bool) : Supply → List Leaf
  | .empty => []
  | .atom id val => [⟨id, path.reverse, val⟩]
  | .sep _ a b => leaves (false :: path) a ++ leaves (true :: path) b

/-- Removing a leaf contracts only the edge made empty by this removal. -/
def Supply.erase (s : Supply) (id : Occurrence) (path : List Bool) : Option Supply :=
  match s, path with
  | .atom i _, [] => if i == id then some .empty else none
  | .sep op a b, false :: rest => do
    let t ← a.erase id rest
    return if t.spent then b else .sep op t b
  | .sep op a b, true :: rest => do
    let t ← b.erase id rest
    return if t.spent then a else .sep op a t
  | _, _ => none

/-- Nonpersistent positions are consumed once. The only operation that
    may add an identical copy checks the Persistent instance again. -/
inductive Recipe where
  | leaf (s : Supply) (id : Occurrence) (path : List Bool)
  | nothing (s : Supply)
  | pair (a b : Recipe)
  | regroup (picked order : Recipe)
  | witness (α pred x : TermExpr) (body : Recipe)
  | keep (taken : Recipe)
  | law (which : Name) (argument : Recipe) (proof : TermExpr)
  | restore (src lhs rhs rest held α pred x eq : TermExpr) (token argument : Recipe)

private def replayLeaf (s : Supply) (id : Occurrence) (path : List Bool) : MetaM TermExpr := do
  match s, path with
  | .atom i e, [] =>
    unless i == id do throwError "replay selected a different occurrence"
    mkAppM ``Take.self #[e]
  | .sep _ a b, false :: rest =>
    let some t := a.erase id rest | throwError "stale left occurrence"
    let rule := if t.spent then ``Take.first else ``Take.left
    mkAppM rule #[← replayLeaf a id rest,b.term]
  | .sep _ a b, true :: rest =>
    let some t := b.erase id rest | throwError "stale right occurrence"
    let rule := if t.spent then ``Take.last else ``Take.right
    mkAppM rule #[a.term,← replayLeaf b id rest]
  | _, _ => throwError "no such resource occurrence"

def Recipe.replay : Recipe → MetaM TermExpr
  | .leaf s id path => replayLeaf s id path
  | .nothing s => mkAppM ``Take.nothing #[s.term]
  | .pair a b => do mkAppM ``Take.pair #[← a.replay,← b.replay]
  | .regroup a b => do mkAppM ``Take.regroup #[← a.replay,← b.replay]
  | .witness α pred x body => do
    mkAppOptM ``Take.witness #[none,none,α,pred,x,← body.replay]
  | .keep taken => do mkAppM ``Take.repeatable #[← taken.replay]
  | .law which arg proof => do
    unless [``Take.after,``Take.only,``Take.focus].contains which do throwError "unknown rule"
    mkAppM which #[← arg.replay,proof]
  | .restore src lhs rhs rest held α pred x eq token argument => do
    mkAppOptM ``Take.restore #[src,lhs,rhs,rest,held,α,pred,x,eq,← token.replay,← argument.replay]

/-- Mode, path and declared direction enter the log separately from
    the actual proof. This local recipe never survives its binder scope. -/
private def Recipe.trace : Recipe → Json
  | .leaf _ id path => Json.mkObj [("origin", toJson id.render),
      ("path",toJson (path.map fun b => if b then 1 else 0))]
  | .nothing _ => toJson "unit"
  | .pair l r => Json.mkObj [("both",Json.arr #[l.trace,r.trace])]
  | .regroup p order => Json.mkObj [("picked",p.trace),("permutation",order.trace)]
  | .witness _ _ _ p => Json.mkObj [("exists",p.trace)]
  | .keep t => Json.mkObj [("persistent",t.trace)]
  | .law tag p h => Json.mkObj [("extract",toJson tag.toString),("input",p.trace),
      ("constants",toJson (h.getUsedConstants.map Name.toString))]
  | .restore _ _ _ _ _ _ _ _ _ u v => Json.mkObj [("consume",u.trace),("restore",v.trace)]

/-- The permutation itself must consume each requested position once.
    Equal-looking propositions remain distinct occurrences. -/
private def regroup (src : Supply) : Supply → MetaM (Recipe × Supply)
  | .empty => throwError "empty demand"
  | .atom id _ => do
    let some leaf := (leaves [] src).find? (·.id == id)
      | throwError "missing demand occurrence"
    let some rest := src.erase id leaf.path | throwError "inconsistent demand occurrence"
    return (.leaf src id leaf.path,rest)
  | .sep _ a b => do
    let (p,rest) ← regroup src a
    let (q,last) ← regroup rest b
    return (.pair p q,last)

/-- An index is local to the current substitution. A non-identical key
    never justifies rejecting a potential definitional equality. -/
private structure Index where
  byHead : Std.HashMap TermExpr (Array Leaf) := {}
  bySupport : Std.HashMap TermExpr (Array Leaf) := {}
  exact : Std.HashMap TermExpr (Array Leaf) := {}
  all : Array Leaf := #[]

private def supportKey (e : TermExpr) : TermExpr :=
  let args := e.getAppArgs
  mkAppN e.getAppFn (args.extract 0 (min args.size 2))


private def index (s : Supply) : MetaM Index := do
  let mut ix : Index := {}
  for l in leaves [] s do
    let e ← instantiateMVars l.value
    let x := {l with value := e}
    let a := e.getAppFn
    let b := supportKey e
    ix := { byHead := ix.byHead.insert a ((ix.byHead.getD a #[]).push x)
            bySupport := ix.bySupport.insert b ((ix.bySupport.getD b #[]).push x)
            exact := ix.exact.insert e ((ix.exact.getD e #[]).push x)
            all := ix.all.push x }
  return ix

private def Index.ordered (ix : Index) (e : TermExpr) : Array Leaf := Id.run do
  let mut out := #[]
  let mut seen : Std.HashSet Occurrence := {}
  for group in [ix.exact.getD e #[], ix.bySupport.getD (supportKey e) #[],
                ix.byHead.getD e.getAppFn #[], ix.all] do
    for leaf in group do
      unless seen.contains leaf.id do
        out := out.push leaf
        seen := seen.insert leaf.id
  return out

private structure Rule where
  name : Name
  proof : TermExpr
  rigid : List Nat
  recover : List Nat
  conditions : List Nat
  cost : Nat := 1

private def audit (e : TermExpr) : MetaM Unit := do
  let term ← zetaReduce (← instantiateMVars e)
  if e.hasSorry || term.hasSorry then throwError "admitted resource rule"
  for name in (e.getUsedConstants ++ term.getUsedConstants) do
    for ax in ← collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "resource rule uses {ax} through {name}"

private def sides (t : TermExpr) : MetaM (TermExpr × TermExpr × Bool) :=
  match_expr t with
  | BIBase.Entails _ _ p q => pure (p,q,false)
  | BIBase.BiEntails _ _ p q => pure (p,q,true)
  | _ => throwError "expected a forward entailment, got {t}"

/-- The demanded output determines rigid binders. An argument of the
    required input can also be recovered by matching a held resource.
    Propositional side conditions must be supplied by the context. -/
private def inspectRule (h : TermExpr) : MetaM Rule := do
  let ty ← inferType h
  audit h
  audit ty
  let label := h.getAppFn.constName?.getD `localResource
  forallTelescope ty fun args result => do
    let (p,q,_) ← sides result
    let mut premises := #[]
    for arg in args do
      let t ← inferType arg
      if ← isProp t then premises := premises.push t
    let mut rigid := []
    let mut recover := []
    let mut conditions := []
    for arg in args, i in [:args.size] do
      if ← isProp (← inferType arg) then
        conditions := i :: conditions
      else if p.containsFVar arg.fvarId! || premises.any (·.containsFVar arg.fvarId!) then
        recover := i :: recover
      else if q.containsFVar arg.fvarId! then
        rigid := i :: rigid
      else if !(← arg.fvarId!.getBinderInfo).isInstImplicit then
        throwError "{label} has a parameter with no input or output position"
    return ⟨label,h,rigid.reverse,recover.reverse,conditions.reverse,1⟩

private def rules (extra : Array TermExpr) : MetaM (Array Rule) := do
  let registered ← (← labelled `cpp_resource).mapM mkConstWithFreshMVarLevels
  (extra ++ registered).mapM inspectRule

elab "cpp_resources" : tactic => withMainContext do
  let rs ← rules #[]
  let rows ← rs.mapM fun r => do
    let ty ← ppExpr (← inferType r.proof)
    return Json.mkObj [("theorem",toJson r.name.toString), ("type",toJson ty.pretty),
      ("direction",toJson "forward"),("cost",toJson r.cost),("rigid",toJson r.rigid),
      ("recover",toJson r.recover),("conditions",toJson r.conditions)]
  logInfo m!"{(Json.arr rows).compress}"

private structure Stats where
  tries : Nat := 0
  rejected : Array String := #[]
  exhausted : Bool := false

private structure Search where
  laws : Array Rule
  stats : IO.Ref Stats
  alternatives : Bool
  cap : Nat

private abbrev Result := Option (Recipe × Supply)
private abbrev Finish := Recipe → Supply → MetaM Result

private def reject (s : Search) (why : String) : MetaM Result := do
  let t ← s.stats.get
  if t.rejected.size < 256 then
    s.stats.set {t with rejected := t.rejected.push why}
  return none

/-- Alternative accounting is monotone. Every other part of MetaM is
    restored on an unsuccessful path, including assignments to siblings. -/
private def attempt (s : Search) (reason : String) (go : MetaM Result) : MetaM Result := do
  let t ← s.stats.get
  if t.tries >= s.cap then
    s.stats.set {t with exhausted := true}
    return none
  s.stats.set {t with tries := t.tries+1}
  let saved ← saveState
  try
    if let some r ← go then return some r
    saved.restore
    reject s reason
  catch ex =>
    saved.restore
    if ex.isInterrupt then throw ex
    reject s (reason ++ " (" ++ (← ex.toMessageData.toString) ++ ")")

private def countMatches (ix : Index) (need : TermExpr) : MetaM Nat := do
  let mut hits := 0
  for x in ix.ordered need do
    let checkpoint ← saveState
    try
      if ← withReducible (isDefEqGuarded need x.value) then hits := hits+1
    finally
      checkpoint.restore
  return hits

private def pattern (depth : Nat) (e : TermExpr) : MetaM TermExpr := do
  let n+1 := depth | return e
  let_expr BIBase.exists _ _ α pred := e | return e
  pattern n (mkApp pred (← mkFreshExprMVar α)).headBeta

/-- Score all leaves of the demand, including those on the other side
    of a nested conjunction. Probe output binders without committing a
    witness. A demand with no direct match may require a transformation. -/
private def choose (ix : Index) (tree : Supply) : MetaM Leaf := do
  let mut best : Option Leaf := none
  let mut score := 2 * (ix.all.size+2)
  for l in leaves [] tree do
    let saved ← saveState
    let (flex,hits) ← try
      let e ← instantiateMVars l.value
      let flexible := e.hasExprMVar || e.isAppOf ``BIBase.exists
      let count ← countMatches ix (← pattern 32 e)
      pure (flexible,count)
    finally saved.restore
    let rank := (if flex then ix.all.size+2 else 0) + (if hits == 0 then ix.all.size+1 else hits)
    if rank < score then
      score := rank
      best := some l
  let some l := best | throwError "no requests"
  return l

private def finishArgs (rule : Rule) (args : Array TermExpr) (info : Array BinderInfo) :
    MetaM Bool := do
  for i in rule.conditions do
    let a := args[i]!
    unless ← a.mvarId!.isAssigned do
      let t ← instantiateMVars (← inferType a)
      let mut candidate := none
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let checkpoint ← saveState
        let hit ← try withReducible (isDefEqGuarded t d.type) finally checkpoint.restore
        if hit then
          if t.hasExprMVar && candidate.isSome then return false
          candidate := some d.fvarId
          if !t.hasExprMVar then break
      let some id := candidate | return false
      unless ← withReducible (isDefEqGuarded t (← id.getType)) do return false
      a.mvarId!.assign (mkFVar id)
  for a in args, bi in info do
    unless ← a.mvarId!.isAssigned do
      let t ← instantiateMVars (← inferType a)
      if bi.isInstImplicit then
        let some inst ← synthInstance? t | return false
        a.mvarId!.assign inst
  for i in rule.recover do
    if (← instantiateMVars args[i]!).hasExprMVar then return false
  for a in args do
    if (← instantiateMVars a).hasExprMVar then return false
  return true

-- Source, target and rule are instantiated with the current substitution.
-- All transformations are forward. Distinct local proofs never share a key.
private abbrev Visited := List (TermExpr × TermExpr × TermExpr)

/-- Both children in a pair are mandatory. The continuation includes
    every later request and the caller's final frame test. Only a
    fully matched continuation selects an alternative. -/
private def plan (s : Search) (depth fuel : Nat) (used : Visited) (atId : Occurrence)
    (src : Supply) (target : TermExpr) (pending : Option Supply) (done : Finish) : MetaM Result := do
  let depth+1 := depth | return ← reject s "branch depth"
  if (← s.stats.get).exhausted then return none
  let need := (← instantiateMVars target).consumeMData.headBeta
  let ix ← index src
  let input ← instantiateMVars src.term
  if (children need).isSome then
    let demand ← match pending with
      | some tree => pure tree
      | none => supply atId need 128
    let chosen ← choose ix demand
    let some laterNeeds := demand.erase chosen.id chosen.path | throwError "stale demand"
    let first := chosen.value
    let op := need.appFn!.appFn!
    let assembled := Supply.sep op (.atom chosen.id first) laterNeeds
    let (order,residue) ← regroup assembled demand
    unless residue.spent do throwError "incomplete permutation"
    let next := match laterNeeds with
      | .atom id _ => id
      | _ => atId
    return ← plan s depth fuel used chosen.id src first none fun p rest => do
      let later (proof : Recipe) (held : Supply) :=
        plan s depth fuel used next held laterNeeds.term (some laterNeeds) fun q out =>
          done (.regroup (.pair proof q) order) out
      if let some result ← later p rest then return some result
      -- Copy only by a checked BI instance. A guessed persistence flag is insufficient.
      attempt s "no persistent copy" do
        let first ← instantiateMVars first
        if first.hasExprMVar then return none
        let cls ← mkAppM ``Persistent #[first]
        let some _ ← synthInstance? cls | return none
        later (.keep p) (.sep op (.atom (chosen.id.child 2) first) rest)
  if need.isAppOf ``BIBase.emp then
    if let some r ← done (.nothing src) src then return some r
  for l in ix.ordered need do
    -- Reject an incompatible leaf without committing even a partial unification.
    let saved ← saveState
    let matchesHere ← try withReducible (isDefEqGuarded l.value need) finally saved.restore
    if !matchesHere then continue
    if let some r ← attempt s ("leaf " ++ l.id.render) do
      unless ← withReducible (isDefEqGuarded l.value need) do return none
      let some rest := src.erase l.id l.path | throwError "inconsistent leaf index"
      done (.leaf src l.id l.path) rest
    then return some r
    if !s.alternatives then return none
  if need.isAppOf ``BIBase.exists then
    let α := need.appFn!.appArg!
    let pred := need.appArg!
    let x ← mkFreshExprMVar α
    return ← plan s depth fuel used (atId.child 0) src (mkApp pred x).headBeta none fun p rest => do
      let w ← instantiateMVars x
      if w.hasExprMVar then return ← reject s "undetermined existential witness"
      done (.witness α pred w p) rest
  if fuel == 0 then return ← reject s "transformation fuel"
  -- Remove a return token before planning its argument. This works
  -- recursively for a changed intermediate model and two distinct wands.
  for l in ix.all do
    let_expr BIBase.forall _ _ α pred := l.value | continue
    if let some r ← attempt s ("restore " ++ l.id.render) do
      let x ← mkFreshExprMVar α
      let body := (mkApp pred x).headBeta
      let_expr BIBase.wand _ _ a b := body | return none
      unless ← withReducible (isDefEqGuarded b need) do return none
      let some held := src.erase l.id l.path | return none
      plan s depth (fuel-1) used (atId.child 3) held a none fun arg rem => do
        if (← instantiateMVars x).hasExprMVar then return none
        let eq ← mkEqRefl body
        done (.restore input a b rem.term held.term α pred x eq (.leaf src l.id l.path) arg) rem
    then return some r
  for rule in s.laws do
    let step := (input,need,← instantiateMVars rule.proof)
    if used.contains step then
      discard <| reject s ("cycle " ++ rule.name.toString)
      continue
    if let some r ← attempt s ("forward " ++ rule.name.toString) do
      let (args,info,t) ← forallMetaTelescope (← inferType rule.proof)
      let (a,b,bi) ← sides t
      let whole ← withReducible (isDefEqGuarded b need)
      if !whole then
        let some (focus,_) := children b | return none
        unless ← withReducible (isDefEqGuarded focus need) do return none
      for i in rule.rigid do
        if (← instantiateMVars args[i]!).hasExprMVar then return none
      if (← instantiateMVars a).isMVar then return none
      plan s depth (fuel-rule.cost) (step::used) (atId.child 4) src a none fun p rest => do
        unless ← finishArgs rule args info do return ← reject s "missing or ambiguous rule premise"
        let term ← instantiateMVars (mkAppN rule.proof args)
        let proof ← if bi then mkAppM ``BIBase.BiEntails.mp #[term] else pure term
        if whole then return ← done (.law ``Take.after p proof) rest
        let b ← instantiateMVars b
        let part ← supply (atId.child 5) b.appArg! 128
        if rest.spent then return ← done (.law ``Take.only p proof) part
        done (.law ``Take.focus p proof) (.sep b.appFn!.appFn! part rest)
    then return some r
  reject s (if s.laws.isEmpty then "no matching permission and no rule supplied"
            else "no resource derivation under the active rules")
termination_by depth

register_option theseus.traceSpatial : Bool := {
  defValue := false
  descr := "show selected resource occurrences, remainder and rejected alternatives"
}

register_option theseus.spatialAttempts : Nat := {
  defValue := 256
  descr := "reduce the resource alternative limit (maximum 256)"
}

private def runPlan (g : MVarId) (root : Occurrence) (s : Search) :
    MetaM (TermExpr × Json) := g.withContext do
  let target ← instantiateMVars (← g.getType)
  let (src,need,frame) ← match_expr target with
    | BIBase.Entails _ _ p q => pure (p,q,none)
    | Take p q f => pure (p,q,some f)
    | _ => throwError "expected an entailment or Take goal"
  let stock ← supply (root.child 0) src 128
  let checkpoint ← s.stats.get
  let action ← plan s 32 8 [] (root.child 1) stock need none fun p rest => do
    if let some f := frame then
      unless ← isDefEq rest.term f do return ← reject s "remainder mismatch"
    else unless rest.spent do return ← reject s "unused resource"
    return some (p,rest)
  let t ← s.stats.get
  let skipped := t.rejected.extract checkpoint.rejected.size t.rejected.size
  let some (p,rest) := action | do
    if t.exhausted then throwError "resource alternative limit {s.cap}"
    throwError "cannot extract {need} from {src}\n{skipped.toList}"
  let evidence ← p.replay
  let result ← if frame.isSome then pure evidence else mkAppM ``Take.finish #[evidence]
  unless ← isDefEq target (← inferType result) do throwError "replay changed the goal"
  let checked ← instantiateMVars result
  if checked.hasMVar || checked.hasSorry then throwError "unresolved resource proof"
  Meta.check checked
  audit checked
  let report := Json.mkObj [("version",toJson 1),("backtrack",toJson s.alternatives),
    ("root",toJson root.render), ("tried",toJson (t.tries-checkpoint.tries)),
    ("total",toJson t.tries), ("limit",toJson s.cap), ("skipped",toJson skipped), ("recipe",p.trace),
    ("remaining",toJson (← ppExpr (← instantiateMVars rest.term)).pretty)]
  return (checked,report)

/-- The old value, generation and frame are output parameters shared by
    extraction and restoration. Both steps run on a private copy of the
    statement. No assignment can escape a failed restoration. -/
private def storePlan (g : MVarId) (root : Occurrence) (s : Search)
    (step : Syntax) : TacticM (TermExpr × Json) := do
  let target ← instantiateMVars (← g.getType)
  let copy ← mkFreshExprMVar target .syntheticOpaque
  let children ← withoutRecover <| evalTacticAt step copy.mvarId!
  let [take] ← children.filterM fun x => do return (← x.getType).isAppOf ``Take
    | throwError "expected one extraction"
  let (input,before) ← try runPlan take (root.child 0) s
    catch e =>
      if e.isInterrupt then throw e
      throwError "store input: {e.toMessageData}"
  take.assign input
  let [post] ← children.filterM fun x => do return !(← x.isAssignedOrDelayedAssigned)
    | throwError "undetermined store parameters"
  let (_,finish) ← post.introN 3
  let (output,after) ← try runPlan finish (root.child 1) s
    catch e =>
      if e.isInterrupt then throw e
      throwError "store restoration: {e.toMessageData}"
  finish.assign output
  let checked ← instantiateMVars copy
  if checked.hasMVar || checked.hasSorry then throwError "incomplete store proof"
  Meta.check checked
  unless ← isDefEq (← inferType checked) target do throwError "wrong store conclusion"
  audit checked
  return (checked,Json.mkObj [("version",toJson 1),("extract",before),("restore",after)])

private def solve (extra : Array Syntax) (backtrack : Bool) (step : Option Syntax := none) :
    TacticM Unit := withMainContext do
  let g ← getMainGoal
  let checkpoint ← Tactic.saveState
  try
    let root : Occurrence := ⟨(← Term.getDeclName?).getD `anonymous,[]⟩
    let (checked,report) ← withNewMCtxDepth do
      let values ← extra.mapM fun e => Term.elabTerm e none
      let budget := min 256 (theseus.spatialAttempts.get (← getOptions))
      let search : Search := ⟨← rules values,← IO.mkRef {},backtrack,budget⟩
      if let some command := step then storePlan g root search command
      else runPlan g root search
    g.assign checked
    replaceMainGoal []
    if theseus.traceSpatial.get (← getOptions) then logInfo m!"{report.compress}"
  catch ex =>
    checkpoint.restore true
    throw ex

syntax "cpp_ordered" (" [" term,* "]")? : tactic
syntax "cpp_reserve" (" [" term,* "]")? : tactic
syntax "cpp_ordered_store " term:arg " at " term:arg (" [" term,* "]")? : tactic
syntax "cpp_reserve_store " term:arg " at " term:arg (" [" term,* "]")? : tactic
syntax "cpp_reserve_write" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| cpp_ordered $[[$rs,*]]?) =>
    solve ((rs.map fun a => a.getElems.map (·.raw)).getD #[]) false
  | `(tactic| cpp_reserve $[[$rs,*]]?) =>
    solve ((rs.map fun a => a.getElems.map (·.raw)).getD #[]) true
  | `(tactic| cpp_ordered_store $rhs at $lhs $[[$rs,*]]?) => do
    let step ← `(tactic| apply ResourceLaw.applyStore $rhs $lhs)
    solve ((rs.map fun a => a.getElems.map (·.raw)).getD #[]) false (some step)
  | `(tactic| cpp_reserve_store $rhs at $lhs $[[$rs,*]]?) => do
    let step ← `(tactic| apply ResourceLaw.applyStore $rhs $lhs)
    solve ((rs.map fun a => a.getElems.map (·.raw)).getD #[]) true (some step)
  | `(tactic| cpp_reserve_write $[[$rs,*]]?) => withMainContext do
    let_expr Statement _ _ stmt _ _ _ := ← instantiateMVars (← getMainTarget)
      | throwError "expected an indexed statement"
    let location ← whnf (← mkAppM ``statementSite #[stmt])
    let label := (getStringValue? location).getD "indexed assignment"
    try
      let step ← `(tactic| (
        apply Statement.framedAssign
        case' rhs => first | exact Eval.lit | apply LocalValue.eval; assumption
        case' lhs => cpp_place))
      solve ((rs.map fun a => a.getElems.map (·.raw)).getD #[]) true (some step)
    catch e =>
      if e.isInterrupt then throw e
      throwError "{label}: {e.toMessageData}"

end SpatialPlan
end Theseus.Framework
