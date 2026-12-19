import Theseus.Framework.BorrowedCalls
import Theseus.Framework.Client

namespace Theseus.Framework.Borrowed
open Logic
variable {α : Type} {F : Family α} {api : Protocol α} {p : Program} {m out : Memory}
  {s : Scope} {n j i k cost : Nat} {r : Instance} {x y : α} {W : Nat → Prop} {γ : GName}
  {a b : Asset α} {ds rest : List (Asset α)} {xs ys : List Int} {ss : List Stmt}
  {id name loc : String} {answer z : Int}


theorem Apart.simple (ne : i ≠ j) : Apart k (.data i xs : Asset α) (.data j ys) :=
  fun _ h h' => ne (Eq.trans (Eq.symm h) h')

theorem Apart.before (ne : i ≠ r.base) (away : i < r.root ∨ r.root + k < i) :
    Apart k (.data i xs) (.object r x) := by
  intro j hj h
  change j = i at hj
  subst j
  exact (show r.root ≤ i ∧ i ≤ r.root+k ∨ i = r.base from h).elim (by omega) ne

theorem Apart.after (ne : i ≠ r.base) (away : i < r.root ∨ r.root + k < i) :
    Apart k (.object r x) (.data i xs) :=
  fun j hr hi => Apart.before (xs := xs) (x := x) ne away j hi hr

theorem Apart.both {t : Instance} (ne : r.base ≠ t.base)
    (left : r.base < t.root ∨ t.root + k < r.base)
    (right : t.base < r.root ∨ r.root + k < t.base)
    (heads : r.root + k < t.root ∨ t.root + k < r.root) :
    Apart k (.object r x) (.object t y) := by
  unfold Apart
  simp only [Asset.contains,Instance.owns,Instance.inside]
  omega

theorem apartRef (ne : i ≠ r.base) (away : i < r.root ∨ r.root + k < i) :
    ¬r.owns k i := by unfold Instance.owns Instance.inside; omega

theorem noLocations : ∀ u ∈ ([] : List (String × Value)), u.2 = .loc (atSlot (exitSlot u)) :=
  by simp

theorem location {v : String × Value} {vs : List (String × Value)}
    (head : v.2 = .loc (atSlot (exitSlot v)))
    (tail : ∀ u ∈ vs, u.2 = .loc (atSlot (exitSlot u))) :
    ∀ u ∈ v::vs, u.2 = .loc (atSlot (exitSlot u)) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|mem
  · exact head
  exact tail _ mem

theorem Finish.atObject {dead : List Nat} {acts : List (String × Value)}
    (sel : Select j ds (.object r x) rest) (eq : j = r.root)
    (sep : Separate api.family.width (.object r x) rest)
    (older : r.base < r.root)
    (tail : ∀ cells : List Int,
      Finish p api s n (.data r.base cells::rest) (dead ++ [r.root]) acts answer) :
    Finish p api s n ds dead (("",.loc (atSlot j))::acts) answer := by
  subst j
  exact Finish.object sel sep older tail

theorem Select.hit (atKey : a.slot = j) : Select j (a::ds) a ds := atKey ▸ Select.first

macro "cpp_borrow_pick" : tactic =>
  `(tactic| solve | repeat' first | (apply Select.hit; rfl) | apply Select.later)

macro "cpp_borrow_plan" : tactic =>
  `(tactic| first
    | apply Plan.array
    | apply Plan.scalar
    | (apply Plan.construct
       case lookup => rfl
       case selected => cpp_borrow_pick)
    | apply Plan.guard
    | apply Plan.returnValue
    )

macro "cpp_borrow_effect" : tactic =>
  `(tactic| first
    | apply Effect.literal
    | (apply Effect.read
       case nameAt => rfl
       case sel => cpp_borrow_pick)
    | apply Effect.notTrue
    | apply Effect.no
    | (apply Effect.equal
       case nameAt => rfl
       case sel => cpp_borrow_pick)
    | (apply Effect.pass
       case matchKey => rfl
       case lookup => rfl
       case selected => cpp_borrow_pick)
    | (apply Effect.output
       case matchKey => rfl
       case lookup => rfl
       case selected => cpp_borrow_pick
       case cell => rfl
       case target => cpp_borrow_pick)
    | (apply Effect.observe
       case matchKey => rfl
       case lookup => rfl
       case selected => cpp_borrow_pick)
    )

macro "cpp_borrow_cleanup" : tactic =>
  `(tactic| first
    | apply Return.prove
    | apply Checked.nil
    | apply Checked.cons
    | (apply Active.data; cpp_borrow_pick)
    | (apply Active.instanceAt; cpp_borrow_pick)
    | (apply Active.buffer; cpp_borrow_pick)
    | apply location
    | exact noLocations
    | apply Finish.last
    | (apply Finish.data; case sel => cpp_borrow_pick)
    | (apply Finish.atObject
       case sel => cpp_borrow_pick
       case' tail => intro)
    | apply Sweep.done
    | (apply Sweep.data; case sel => cpp_borrow_pick)
    | apply Separate.nil
    | apply Separate.cons
    )

macro "cpp_borrow_apart" : tactic =>
  `(tactic| first
    | apply Apart.simple
    | apply Apart.before
    | apply Apart.after
    | apply Apart.both
    )

class Interface (S : Prop) (α : outParam Type) (p : outParam Program)
    (api : outParam (Protocol α)) : Prop where
  use : S → Contract p api

instance direct : Interface (Contract p api) α p api := ⟨fun h => h⟩

theorem contractOf {S : Prop} [Interface S α p api] (proof : S) : Contract p api :=
  Interface.use proof

open Lean Meta Elab Tactic

/-- Reduce only the concrete state threaded from the last transition.
Keep the program, specifications and borrowed payloads (including symbolic
replication counts) intact. A definitional equality check links the smaller
state to the unmodified proof rule. -/
private def compact : Lean.Expr → MetaM Lean.Expr
  | ds@(.app (.app ctor a) tail) => do
    if !ds.isAppOf ``List.cons then return ds
    let value ← if a.isAppOf ``Asset.object then reduce a else pure a
    return mkApp2 ctor value (← compact tail)
  | ds => pure ds

private def compactState (goal : Lean.Expr) : TacticM Unit := do
  let mut args := goal.getAppArgs
  args := args.set! 3 (← reduce args[3]!)
  args := args.set! 4 (← reduce args[4]!)
  args := args.set! 5 (← compact args[5]!)
  let target := mkAppN goal.getAppFn args
  if target != goal then
    replaceMainGoal [← (← getMainGoal).change target]

elab "cpp_borrow_next" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let args := goal.getAppArgs
  if goal.isAppOf ``Plan || goal.isAppOf ``Effect then
    if args[4]!.hasExprMVar || args[5]!.hasExprMVar then throwUnsupportedSyntax
    if goal.isAppOf ``Plan then
      compactState goal
      evalTactic (← `(tactic| cpp_borrow_plan))
    else
      let info ← mkAppM ``Theseus.Expr.info #[args[6]!]
      let loc ← whnf (← mkAppM ``Info.atLoc #[info])
      let site := (getStringValue? loc).getD "expression"
      let old := (← getGoals).drop 1
      evalTactic (← `(tactic| cpp_borrow_effect))
      for sub in ← getGoals do
        unless old.contains sub do sub.setTag ((← sub.getTag) ++ Name.mkSimple site)
  else if goal.hasExprMVar then throwUnsupportedSyntax
  else if goal.isAppOf ``Apart then
    evalTactic (← `(tactic| cpp_borrow_apart))
  else if [``Return,``Active,``Checked,``Finish,``Sweep,``Separate].any goal.isAppOf || goal.isForall then
    evalTactic (← `(tactic| cpp_borrow_cleanup))
  else
    evalTactic (← `(tactic| first
    | rfl
    | exact of_decide_eq_true rfl
    | (unfold Fits; exact of_decide_eq_true rfl)
    | (apply apartRef <;> exact of_decide_eq_true rfl)))

private def candidates (p : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let mut found := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail || !(← isProp decl.type) then continue
    let some term ← observing? (mkAppM ``contractOf #[decl.toExpr]) | continue
    let_expr Contract _ program _ := ← inferType term | continue
    if ← isDefEq p program then found := found.push term
  return found

@[tactic cppClient] def client : Tactic := fun _ => withMainContext do
  let_expr VerifiedMain p _ _ := ← instantiateMVars (← getMainTarget) | throwUnsupportedSyntax
  let specs ← candidates p
  if specs.isEmpty then throwUnsupportedSyntax
  unless specs.size == 1 do
    (← getMainGoal).setTag (Name.mkSimple "ambiguous borrowed-object contracts for this program")
    return
  let old := (← getGoals).drop 1
  let term ← Term.exprToSyntax specs[0]!
  evalTactic (← `(tactic| focus (
    apply verify $term
    case entry => first | assumption | rfl
    repeat' cpp_borrow_next)))
  for sub in ← getGoals do
    if old.contains sub then continue
    sub.withContext do
      let_expr Effect _ _ _ _ _ _ e _ _ _ := ← instantiateMVars (← sub.getType) | return
      let info ← mkAppM ``Theseus.Expr.info #[e]
      let loc ← whnf (← mkAppM ``Info.atLoc #[info])
      let site := (getStringValue? loc).getD "expression"
      sub.setTag (Name.mkSimple s!"{site}: check for a unique method, live receiver and argument ownership")

end Theseus.Framework.Borrowed
