import Theseus.Framework.CallRefutation
import Theseus.Framework.MutableInfer

/-! Test one concrete integer-array call against an explicit postcondition.
    The source selection fixes every parameter position and the frame cost.
    The list may be empty via a zero-length borrow of a live allocation. -/
namespace Theseus.Framework.Buffer.Mutable.Concrete
open Logic Logic.Indexed

def base : Addr := ⟨({} : Memory).blocks.size,0⟩

def data (xs : List Int) : Block :=
  { storage := .auto, ty := some .int, size := max 1 xs.length, fill := .num 0
    cells := Std.TreeMap.ofList ((xs.map Value.num).zipIdx.map Prod.swap) }

def caller (xs : List Int) : Memory :=
  { blocks := ({} : Memory).blocks.push (some (data xs))
    scopes := [{ names := [("input",base)], owned := [base.block] }] }

theorem range (xs : List Int) : Range (caller xs) base xs.length :=
  ⟨by decide, ⟨data xs, rfl, rfl, rfl, by simp [base,data, Nat.le_max_right]⟩, rfl⟩

def info : Info := ⟨.int,.prvalue,""⟩

def operand (n : Nat) : Scalar.Arg → Expr
  | .ptr .. => .cast ⟨.ptr .int,.prvalue,""⟩ "ArrayToPointerDecay"
      (.var ⟨.array .int (max 1 n),.lvalue,""⟩ "input")
  | .int _ x => .lit info x

variable {p : Program}

def layout (d : Definition p) (plan : Flow.Plan) : Scalar.Layout Int :=
  Scalar.layoutOf d fun a n x => plan.params.map fun id =>
    if id == plan.ptr then .ptr a else if id == plan.len then .int n else .int x

def args (d : Definition p) (plan : Flow.Plan) (xs : List Int) (key : Int) :=
  (layout d plan base xs.length key).map (operand xs.length)

def call (d : Definition p) (plan : Flow.Plan) (xs : List Int) (key : Int) :=
  Expr.call info d.key (args d plan xs key)

def specimen (d : Definition p) (allowed : List Int → Int → Prop)
    (writes : List Int → Int → Nat → Prop) (result : Mutable.Post) : Prop :=
  ∃ plan, Flow.discover d.fn = .ok plan ∧
    Contract p d.key (layout d plan) allowed plan.slots
      (fun xs k a v => outside writes xs k a ∧ result xs k a v)

def observedInt : Option Outcome → Option Int
  | some (.normal n) => some n
  | _ => none

theorem observed_eq {o : Option Outcome} {z : Int} (h : observedInt o = some z) :
    o = some (.normal z) := by
  match o with
  | none | some (.fault _) | some (.terminated _) => contradiction
  | some (.normal r) => exact congrArg (fun n => some (Outcome.normal n)) (Option.some.inj h)

/-- A witnessed run has the actual result and refutes the contract for
    the same selected entry. A timeout or a fault supplies neither. -/
def Disproves (d : Definition p) (allowed : List Int → Int → Prop)
    (writes : List Int → Int → Nat → Prop) (result : Mutable.Post)
    (xs : List Int) (key z : Int) : Prop :=
  (∃ plan, Flow.discover d.fn = .ok plan ∧
    returns p (call d plan xs key) (caller xs) z) ∧ allowed xs key ∧
    (Fits key ∧ Fits xs.length ∧ ∀ x ∈ xs, Fits x) ∧
    (∀ ys, result xs key ys (.num z) → ys.length = xs.length → False) ∧
    ¬ specimen d allowed writes result

theorem checked {d : Definition p} {allowed : List Int → Int → Prop}
    {writes : List Int → Int → Nat → Prop} {result : Mutable.Post}
    {xs : List Int} {key z : Int} (fuel : Nat)
    (plan : Flow.Plan)
    (found : Flow.discover d.fn = .ok plan)
    (values : List.Forall₂ (fun e v => Eval p e (caller xs) v (caller xs))
      (args d plan xs key) ((layout d plan base xs.length key).map Scalar.Arg.value))
    (fits : Fits key ∧ Fits xs.length ∧ ∀ x ∈ xs, Fits x)
    (permit : allowed xs key) (room : (caller xs).blocks.size + plan.slots ≤ 2^31)
    (unique : ((grants base 0 xs).map Prod.fst).Nodup)
    (cells : (checkBatch (caller xs) (grants base 0 xs)).isSome)
    (obs : observedInt (run p fuel (.live [.eval (call d plan xs key)] [] (caller xs))) = some z)
    (reject : ∀ ys, result xs key ys (.num z) → ys.length = xs.length → False) :
    Disproves d allowed writes result xs key z := by
  have path := executes (observed_eq obs)
  refine ⟨⟨plan,found,path⟩, permit, fits, reject, ?_⟩
  rintro ⟨other,h,spec⟩
  rw [found] at h
  cases h
  obtain ⟨ys,ok,len⟩ := consequence spec values (range xs) permit room unique cells path
  exact reject ys ok.2 len

/-- Compute a candidate normal return. The proof checks the same
    machine run independently, with the selected plan exposed. -/
def sample {p : Program} (d : Definition p) (xs : List Int) (key : Int) (fuel : Nat) :
    Option Int := do
  let plan ← (Flow.discover d.fn).toOption
  observedInt (run p fuel (.live [.eval (call d plan xs key)] [] (caller xs)))

open Lean Meta Elab Command ConfigEval.EvalExpr

private def head (e : Lean.Expr) : MetaM Lean.Expr := do
  let .ok v := Kernel.whnf (← getEnv) {} e | throwError "failed to reduce call"
  return v

elab "cpp_refute_call " tag:ident " from " d:ident " input " xs:term:arg
    " key " key:term:arg " within " fuel:num : command => do
  if fuel.getNat > 1024 then throwError "call budget exceeds 1024 steps"
  let sel ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo d
  let ns := sel.getPrefix
  unless sel == ns ++ `selected do throwError "expected a discovery selection"
  let name := (← getCurrNamespace) ++ tag.getId
  if (← getEnv).contains name then throwError "expected a fresh declaration name"
  let pre := mkIdent (ns ++ `allowed)
  let frame := mkIdent (ns ++ `writes)
  let post := mkIdent (ns ++ `result)
  let _ ← Flow.analyzePlan "call" d
  let val ← liftTermElabM do
    let t ← Term.elabTermAndSynthesize (← `(sample $d $xs $key $fuel)) none
    withTransparency .all do
      let closed ← instantiateMVars t
      if closed.hasFVar || closed.hasMVar || closed.hasSorry then throwError "expected closed inputs"
      let e ← head closed
      unless e.isAppOf ``Option.some do throwError "no normal return within {fuel.getNat} steps"
      let i ← head e.appArg!
      unless i.isAppOfArity ``Int.ofNat 1 || i.isAppOfArity ``Int.negSucc 1 do
        throwError "unresolved integer result"
      evalIntExpr (mkApp i.appFn! (← head i.appArg!))
  let num := Syntax.mkNumLit (toString val.natAbs)
  let z ← if val < 0 then `((-$num : Int)) else `(($num : Int))
  let proof ← `(theorem $tag : Disproves $d $pre $frame $post $xs $key $z := by
    refine checked $fuel ((Flow.discover (Definition.fn $d)).toOption.getD default) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · repeat' first
        | apply List.Forall₂.nil
        | apply List.Forall₂.cons
        | exact Eval.cast (Eval.var rfl) (by decide) rfl
        | exact Eval.lit
    · unfold Fits
      decide
    · unfold $pre
      decide
    · decide
    · decide
    · decide
    · decide +kernel
    · intro ys
      unfold $post
      simp
      all_goals omega)
  let saved ← get
  try
    withScope (fun sc => {sc with opts := Elab.async.set sc.opts false}) do
      elabCommand proof
    let some decl := (← getEnv).checked.get.find? name | throwError "missing call refutation"
    let some body := decl.value? (allowOpaque := true) | throwError "missing proof"
    if (← get).messages.hasErrors || body.hasSorry || body.hasMVar || decl.type.hasSorry then
      throwError "unproved refutation"
  catch _ =>
    set saved
    throwError "inconclusive, check the input domain, call layout and postcondition at return {val}"
  logInfo m!"{sel} returned {val}, contract refuted"

end Theseus.Framework.Buffer.Mutable.Concrete
