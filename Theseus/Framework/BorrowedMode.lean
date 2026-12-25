import Theseus.Framework.BorrowedEffects
import Theseus.Framework.Client

noncomputable section
namespace Theseus.Framework.Borrowed
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type} {F : Family α} {api : Protocol α} {p : Program} {m out : Memory}
  {s : Scope} {n j i k cost : Nat} {r : Instance} {x y : α} {W : Nat → Prop} {γ : GName}
  {a b : Asset α} {ds rest : List (Asset α)} {xs ys : List Int} {ss : List Stmt}
  {id name loc : String} {answer z : Int}

section
variable {call addr obj arg cast : Info} {v : Value} {other : List (Asset α)}
  {u : Int} {recv : String} {k : Code} {Φ : Post}

theorem receiver (ctx : Context F m s n ds) (live : F.live r m)
    (lookup : Located s recv j) (root : j = r.root) (ptr : addr.ty = .ptr (.record F.cls)) :
    Eval p (.unary addr "&" false (.var obj recv)) m (.ptr (atSlot r.root)) m := by
  subst j
  cases addr
  simp only at ptr
  subst_vars
  exact Object.addressOf (Eval.var (ctx.lookup lookup)) (F.address live)

theorem use (ctx : Context F m s n ds)
    (selected : Select j ds (.object r x) rest)
    (callRule : Apply γ p e m k [] (F.view r) x y v cost W noExtra noExtra)
    (writes : ∀ i, W i → r.owns F.width i)
    (sep : Separate F.width (.object r x) rest)
    (tail : ∀ out, Context F out s (n+cost) (.object r y::rest) →
      iprop(heap γ out ∗ Wallet F γ (.object r y::rest) ⊢ wp p (.live k [v] out) [] Φ)) :
    heap γ m ∗ Wallet F γ ds ⊢ wp p (.live (.eval e :: k) [] m) [] Φ := by
  have part := selected.get (F := F) (γ := γ)
  rw [Token] at part
  refine BIBase.Entails.trans (sep_mono_right part) ?_
  refine BIBase.Entails.trans ?_ (callRule.use
    (R := iprop(owner γ r.base .auto .int r.size ∗ Wallet F γ rest)) ?_)
  · dsimp only [Family.view,noExtra]
    iintro ⟨W,⟨O,A⟩,F⟩
    iframe
  intro out live ch
  have done := tail out ((ctx.perm selected.perm).call ch live writes sep)
  rw [Wallet,Token] at done
  dsimp only [Family.view,noExtra]
  iintro ⟨W,Q,-,A,F⟩
  iapply done
  iframe

private theorem matching {β : Type} {opts : List β} {key : β → String} {op : β}
    (hit : opts.filter (fun o => key o == name) = [op]) : op ∈ opts ∧ key op = name := by
  have mem : op ∈ opts.filter (fun o => key o == name) := hit.symm ▸ List.mem_singleton_self _
  simpa using List.mem_filter.mp mem

theorem Effect.pass {op : ValueMethod α}
    (matchKey : api.values.filter (fun o => o.name == name) = [op])
    (lookup : Located s recv j) (selected : Select j ds (.object r x) rest)
    (root : j = r.root) (ptr : addr.ty = .ptr (.record api.family.cls))
    (lit : Theseus.literal arg z = .num z) (fits : Fits z)
    (room : n + op.cost ≤ 2^31) (sep : Separate api.family.width (.object r x) rest)
    («returns» : op.result r.size x z = v) :
    Effect p api s n ds (.call call name [.unary addr "&" false (.var obj recv),.lit arg z])
      v (n+op.cost) (.object r (op.next r.size x z)::rest) := by
  intro spec γ m k Φ h ordinary tail
  obtain ⟨mem,rfl⟩ := matching (key := ValueMethod.name) matchKey
  subst v
  obtain ⟨W,writes,rule⟩ := spec.pass _ mem r x z fits
  obtain ⟨live,_⟩ := (h.perm selected.perm).valid _ (.head _)
  have val : Eval p (.lit arg z) m (.num z) m := by rw [← lit]; exact Eval.lit
  exact use h selected (rule.unary (receiver h live lookup root ptr) val ordinary live
    (by rw [h.size]; exact room)) writes sep tail

theorem Effect.observe {op : Observer α}
    (matchKey : api.observers.filter (fun o => o.name == name) = [op])
    (lookup : Located s recv j) (selected : Select j ds (.object r x) rest)
    (root : j = r.root) (ptr : addr.ty = .ptr (.record api.family.cls))
    (room : n + op.cost ≤ 2^31) (sep : Separate api.family.width (.object r x) rest) :
    Effect p api s n ds (.call call name
      [.unary addr "&" false (.cast cast "NoOp" (.var obj recv))])
      (.num (op.result r.size x)) (n+op.cost) (.object r x::rest) := by
  intro spec γ m k Φ h ordinary tail
  obtain ⟨mem,rfl⟩ := matching (key := Observer.name) matchKey
  obtain ⟨live,_⟩ := (h.perm selected.perm).valid _ (.head _)
  have self : Eval p (.unary addr "&" false (.cast cast "NoOp" (.var obj recv)))
      m (.ptr (atSlot r.root)) m := by
    subst j
    cases addr
    simp only at ptr
    subst_vars
    exact Object.addressOf (Eval.cast (Eval.var (h.lookup lookup)) (by decide) rfl)
      (api.family.address live)
  exact use h selected ((spec.query _ mem r x).nullary self ordinary live
    (by rw [h.size]; exact room)) (fun _ => False.elim) sep tail

theorem Effect.output {op : RefMethod α}
    (matchKey : api.refs.filter (fun o => o.name == name) = [op])
    (lookup : Located s recv j) (selected : Select j ds (.object r x) rest)
    (cell : Located s id i) (target : Select i rest (.data i [z]) other)
    (root : j = r.root) (ptr : addr.ty = .ptr (.record api.family.cls))
    (room : n + op.cost ≤ 2^31) (distinct : ¬r.owns api.family.width i)
    (sep : Separate api.family.width (.object r x) other)
    (apart : Separate api.family.width (.data i [z]) other)
    («returns» : op.result r.size x z = v) :
    Effect p api s n ds (.call call name [.unary addr "&" false (.var obj recv),.var arg id])
      v (n+op.cost) (.object r (op.next r.size x z)::.data i [op.write r.size x z]::other) := by
  intro spec γ m k Φ h ordinary tail
  obtain ⟨mem,rfl⟩ := matching (key := fun o : RefMethod α => o.name) matchKey
  subst v
  have perm := selected.perm.trans (List.Perm.cons _ target.perm)
  have ctx := h.perm perm
  obtain ⟨W,writes,rule⟩ := spec.output _ mem r x i z distinct
  obtain ⟨live,_⟩ := ctx.valid _ (.head _)
  have loc : Eval p (.var arg id) m (.loc (atSlot i)) m := Eval.var (h.lookup cell)
  have step := rule.unary (i := call) (γ := γ) (vs := []) (receiver (obj := obj) h live
    lookup root ptr) loc ordinary live (by rw [h.size]; exact room)
  have part := Wallet.perm (F := api.family) (γ := γ) perm
  simp only [Wallet,Token,slice,List.length_cons,List.length_nil] at part
  let frame := iprop(owner γ r.base .auto .int r.size ∗ owner γ i .auto .int 1 ∗
    Wallet api.family γ other)
  refine BIBase.Entails.trans (sep_mono_right part) ?_
  refine BIBase.Entails.trans ?_ (step.use (R := frame) ?_)
  · dsimp only [Family.view,reference,frame]
    iintro ⟨W,⟨Q,A⟩,⟨O,X,-⟩,F⟩
    iframe
  intro out active change
  have done := tail out (ctx.output change active writes sep apart)
  simp only [Wallet,Token,slice,List.length_cons,List.length_nil] at done
  dsimp only [Family.view,reference,frame]
  iintro ⟨W,Q,X,A,O,F⟩
  iapply done
  iframe

end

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

private def planStep : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| first
    | apply Plan.array
    | apply Plan.scalar
    | (apply Plan.construct
       case lookup => rfl
       case selected => cpp_borrow_pick)
    | apply Plan.guard
    | apply Plan.returnValue
    ))

private def effectStep : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| first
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
       case matchKey | lookup => rfl
       case selected => cpp_borrow_pick)
    | (apply Effect.output
       case matchKey | lookup => rfl
       case selected => cpp_borrow_pick
       case cell => rfl
       case target => cpp_borrow_pick)
    | (apply Effect.observe
       case matchKey | lookup => rfl
       case selected => cpp_borrow_pick)
    ))

private def cleanupStep : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| first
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
    ))

private def apartStep : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| first
    | apply Apart.simple
    | apply Apart.before
    | apply Apart.after
    | apply Apart.both
    ))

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
      planStep
    else
      let info ← mkAppM ``Theseus.Expr.info #[args[6]!]
      let loc ← whnf (← mkAppM ``Info.atLoc #[info])
      let site := (getStringValue? loc).getD "expression"
      let old := (← getGoals).drop 1
      effectStep
      for sub in ← getGoals do
        unless old.contains sub do sub.setTag ((← sub.getTag) ++ Name.mkSimple site)
  else if goal.hasExprMVar then throwUnsupportedSyntax
  else if goal.isAppOf ``Apart then
    apartStep
  else if [``Return,``Active,``Checked,``Finish,``Sweep,``Separate].any goal.isAppOf || goal.isForall then
    cleanupStep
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
