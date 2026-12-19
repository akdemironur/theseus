import Theseus.Framework.RangeCall
import Theseus.Framework.SelectionMode

/-! Loop annotations mention integer bindings in lexical order (nearest
    first), cumulative slots, contents and a natural measure. All names,
    pointer bindings and source positions come from the current command. -/
namespace Theseus.Framework.Buffer
open Logic Logic.Indexed

def fillLevel (values : List Int) : List Binding → List Binding
  | [] => []
  | d :: ds =>
    if d.ty == .int then
      match values with
      | [] => d :: ds
      | x :: xs => {d with val := some (.num x)} :: fillLevel xs ds
    else d :: fillLevel values ds

def fill (values : List Int) : Env → Env
  | [] => []
  | ds :: env =>
    fillLevel values ds :: fill (values.drop (ds.countP (fun d => d.ty == .int))) env

structure Loop (α : Type) where
  valid : α → Prop
  slots : α → Nat
  locals : α → List Int
  data : α → List Int
  rank : α → Nat

def Loop.reach {α : Type} (ann : Loop α) (initial : Env) : Invariant :=
  fun rank ρ n ys => ∃ s, ann.valid s ∧ rank = ann.rank s ∧
    ρ = fill (ann.locals s) initial ∧ n = ann.slots s ∧ ys = ann.data s

variable {α : Type} {p : Program} {c : Input} {env : Env} {ys : List Int}
  {test : Expr} {step : Stmt} {n : Nat} {Q : PostState} {ss : List Stmt}

theorem Runs.annotate (ann : Loop α) (start : α)
    (initial : ann.valid start)
    (locals : env = fill (ann.locals start) env)
    (cost : n = ann.slots start) (content : ys = ann.data start)
    (guard : ∀ s, ann.valid s → Read p c (fill (ann.locals s) env) (ann.data s)
      test (boolean (decide (0 < ann.rank s))))
    (body : ∀ s, ann.valid s → 0 < ann.rank s →
      Runs p c (fill (ann.locals s) env) (ann.slots s) (ann.data s) [step]
        (fun ρ' n' ys' => ∃ t, ann.valid t ∧ ann.rank t < ann.rank s ∧
          ρ' = fill (ann.locals t) env ∧ n' = ann.slots t ∧ ys' = ann.data t))
    (exit : ∀ s, ann.valid s → ann.rank s = 0 →
      Runs p c (fill (ann.locals s) env) (ann.slots s) (ann.data s) ss Q) :
    Runs p c env n ys (.loop test step .skip true :: ss) Q := by
  apply Runs.loop (ann.reach env) (ann.rank start)
  · exact ⟨start,initial,rfl,locals,cost,content⟩
  · rintro _ _ _ _ ⟨s,valid,rfl,rfl,rfl,rfl⟩
    exact guard s valid
  · rintro _ _ _ _ ⟨s,valid,rfl,rfl,rfl,rfl⟩ pos store cur R k vs w Φ f next
    apply body s valid pos _ _ _ _ _ _ _ f
    rintro _ _ _ _ _ ⟨t,ok,lt,rfl,rfl,rfl⟩ f'
    exact next _ _ _ _ _ ⟨_,lt,t,ok,rfl,rfl,rfl,rfl⟩ f'
  · rintro _ _ _ ⟨s,valid,eq,rfl,rfl,rfl⟩
    exact exit s valid eq.symm

theorem less {x y : Int} {P : Prop} [Decidable P] {t : Ty}
    (eq : x < y ↔ P) :
    integerOp t "<" x y = .ok (boolean (decide P)) := by
  change Except.ok (boolean (decide (x < y))) = _
  simp [eq]

theorem sub {x y : Int} (h : Fits (x-y)) :
    integerOp .int "-" x y = .ok (.num (x-y)) := arithmetic_int h

theorem add {x y : Int} (h : Fits (x+y)) :
    integerOp .int "+" x y = .ok (.num (x+y)) := arithmetic_int h

theorem Runs.close {ds : List Binding} (rest : Runs p c env n ys ss Q) :
    Runs p c (ds::env) n ys [] (fun ρ n' ys' =>
      ∃ ds tail, ρ = ds::tail ∧ Runs p c tail n' ys' ss Q) :=
  Runs.done ⟨_,_,rfl,rest⟩

theorem Read.int {i : Info} {x : Int} (raw : Theseus.literal i x = .num x) :
    Read p c env ys (.lit i x) (.num x) := Read.literal raw

section Lookup
variable {d e : Binding} {ds : List Binding} {id : String}

theorem resolveHere (eq : id = d.id) :
    resolve ((d::ds)::env) id = some d := by simp [resolve,eq]

theorem resolveLater (skip : id ≠ d.id) (tail : resolve (ds::env) id = some e) :
    resolve ((d::ds)::env) id = some e := by
  simpa [resolve,List.find?_cons,skip] using tail

theorem resolveOuter (outer : resolve env id = some e) :
    resolve ([]::env) id = some e := outer

end Lookup

macro "cpp_range_hit" : tactic =>
  `(tactic| first | rfl | (solve
    | repeat' first
      | (apply resolveHere; rfl)
      | apply resolveOuter
      | (apply resolveLater; case skip => first | assumption | exact Ne.symm (by assumption))))

theorem predIndex {x : Nat} (h : 1 ≤ x) : (↑x:Int)-1 = ↑(x-1) := by omega

macro "cpp_range_pure" : tactic =>
  `(tactic| first
    | (apply predIndex; omega)
    | (rw [List.getElem?_set_ne (by omega)]; assumption)
    | (apply List.getElem?_set_self; omega)
    | assumption | rfl | decide | (unfold Fits; omega) | omega
    | apply List.getElem?_eq_getElem)

macro "cpp_range_read_step" : tactic =>
  `(tactic| first
    | (apply Read.int; rfl')
    | (apply Read.localVar
       · cpp_range_hit
       · rfl
       · trivial
       · intro h; cases h)
    | (apply Read.binary
       case order => rfl
       case flat => rfl
       case scalar => rfl
       case plain => rfl
       case pair => rfl)
    | apply Read.atIndex
    | apply sub
    | apply add
    | apply less)

macro "cpp_range_command" : tactic =>
  `(tactic| first
    | apply Runs.close
    | apply Runs.done
    | apply Runs.block
    | apply Runs.sequence
    | apply Runs.skip
    | (apply Runs.localInt; case plain => rfl)
    | (apply Runs.decrease
       case hit => cpp_range_hit
       case ty => rfl
       case old => rfl
       case result => rfl)
    | (apply Runs.increase
       case hit => cpp_range_hit
       case ty => rfl
       case old => rfl
       case result => rfl)
    | apply Runs.write
    | (apply Runs.localWrite
       case hit => cpp_range_hit
       case ty => rfl
       case old => rfl))

private def firstSite : List Stmt → String
  | .eval e :: _ | .decl _ e :: _ | .branch e .. :: _ | .loop e .. :: _ => e.info.atLoc
  | _ => ""

private def readSite (e : Expr) := e.info.atLoc

section Trace
open Lean Meta Elab Tactic

private def location (target : Lean.Expr) : MetaM String := withTransparency .all do
  let site ← match_expr target with
    | Runs _ _ _ _ _ ss _ => mkAppM ``firstSite #[ss]
    | Read _ _ _ _ e _ => mkAppM ``readSite #[e]
    | _ => return ""
  return (getStringValue? (← whnf site)).getD ""

/-- Apply one verified rule. Tag its premises with the selected
    expression's location when the translation is concrete. -/
elab "cpp_range_step" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let prior := (← getGoals).drop 1
  let site ← location target
  evalTactic (← `(tactic| first | cpp_range_command | cpp_range_read_step | cpp_range_pure))
  unless site.isEmpty do
    for g in ← getGoals do
      unless prior.contains g do
        let next ← instantiateMVars (← g.getType)
        unless next.isAppOf ``Runs do
          g.setTag ((← g.getTag) ++ Name.mkSimple site)

elab "cpp_range_loop " ann:term:arg start:term:arg : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let site ← location target
  let prior := (← getGoals).drop 1
  evalTactic (← `(tactic| (
    apply Runs.annotate $ann $start
    all_goals try rfl)))
  unless site.isEmpty do
    for g in ← getGoals do
      unless prior.contains g do
        g.setTag ((← g.getTag) ++ Name.mkSimple site)

/-- Emit one line per remaining VC. Names include the path through
    the proof tree and source location where available. -/
elab "cpp_range_report" : tactic => do
  for g in ← getUnsolvedGoals do
    g.withContext do
      let target ← instantiateMVars (← g.getType)
      let mut path := #[]
      for decl in ← getLCtx do
        if !decl.isImplementationDetail && (← isProp decl.type) then
          path := path.push (toJson (← ppExpr decl.type).pretty)
      let row := Json.mkObj [("case", toJson (← g.getTag).toString),
        ("assumptions", Json.arr path), ("goal", toJson (← ppExpr target).pretty)]
      logInfo m!"{row.compress}"

end Trace

macro "cpp_range_run" : tactic => `(tactic| repeat' cpp_range_step)

macro "cpp_range_enter " d:term:arg : tactic =>
  `(tactic| (
    apply implement $d (by rfl) (by rfl) (by decide) (by decide) (by decide)
    case' base => try (intros; cpp_range_pure)))

macro "cpp_range_if " path:term:arg : tactic =>
  `(tactic| (
    apply Runs.branch $path
    case' guard => cpp_range_run
    case' positive => intro; cpp_range_run
    case' negative => intro; cpp_range_run))

end Theseus.Framework.Buffer
