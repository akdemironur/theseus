import Theseus.Framework.Boundary
import Theseus.Framework.FailedMode

namespace Theseus.Framework.Boundary
open Logic
open scoped CoreLife.Validator

variable {p : Program} {i : Info} {k : Code} {vs saved : Stack} {v : Value}
  {m out : Memory} {n z : Int} {e : Expr}

theorem Returned.receive {id : String} {body : List Stmt}
    (read : m.load v = .ok (.num n))
    (bind : m.enter.bind id false (.num n) (some .int) = .ok out)
    (tail : Returned p (.live (body.map Instr.exec ++ .leave :: .leave ::
      .endCatch ⟨.int,v⟩ :: k) saved out.enter) z) :
    Returned p (.live (.propagate ⟨.int,v⟩ ::
      .handler [(some ⟨id,.int,false⟩,.block body)] saved :: k) vs m) z :=
  tail.step ((Arguments.catchInt rfl read bind).trans Arguments.block)

theorem Returned.ret (read : Source.Reads p (Source.Access m) e n)
    (tail : Returned p (.live (.jump .ret :: k) (.num n :: vs) m) z) :
    Returned p (.live (.exec (.ret (some e)) :: k) vs m) z :=
  tail.step (Arguments.ret (read _ (fun _ _ fact => fact)))

theorem Returned.leave {rest : Code}
    (scan : unwind .ret k = .leave :: .jump .ret :: rest)
    (quiet : m.actions = [])
    (tail : Returned p (.live (.jump .ret :: rest) vs m.leave) z) :
    Returned p (.live (.jump .ret :: k) vs m) z :=
  tail.step (Failure.resumed scan quiet)

theorem Returned.release {ex : ExceptionObject}
    (release : releaseException ex (.jump .ret :: k) vs m =
      .live (.jump .ret :: k) vs out)
    (tail : Returned p (.live (.jump .ret :: k) vs out) z) :
    Returned p (.live (.jump .ret :: .endCatch ex :: k) vs m) z :=
  tail.step (Arguments.endCaught release)

macro "cpp_boundary_read" : tactic =>
  `(tactic| (cpp_scope_read
             all_goals try (unfold Fits; decide +kernel)))

local syntax "cpp_boundary_step" : tactic
macro_rules
| `(tactic| cpp_boundary_step) =>
  `(tactic| first
    | refine Path.step Arguments.block ?_
    | refine Path.step Arguments.seq ?_
    | refine Path.step Arguments.attempt ?_
    | refine Path.step (Arguments.declLit rfl rfl) ?_
    | (apply Path.call
       case arg => cpp_boundary_read
       case direct => rfl
       case launch => cpp_ctor_eq)
    | (apply Path.construct
       case reserve => cpp_ctor_eq
       case arg => cpp_boundary_read
       case launch => cpp_ctor_eq)
    | (apply Path.leave
       case scan => cpp_ctor_eq
       case quiet => lifetime_eq)
    | (apply Path.abort
       case broken => cpp_pending))

macro "cpp_boundary_handler" : tactic =>
  `(tactic| (
    apply Returned.receive
    case read | bind => cpp_ctor_eq
    apply Returned.ret
    case read => cpp_boundary_read
    repeat first
      | (apply Returned.release; case release => cpp_ctor_eq)
      | (apply Returned.leave
         case scan => cpp_ctor_eq
         case quiet => lifetime_eq)
    apply Returned.done
    case quiet => lifetime_eq
    case empty => unfold Empty; lifetime_eq
    case answer => rfl))

open Lean Meta Elab Tactic

private def site (goal : Lean.Expr) : MetaM String := do
  let_expr Path _ s _ _ := goal | return ""
  let_expr State.live cmds _ _ := ← whnf s | return ""
  let_expr List.cons _ instr _ := ← whnf cmds | return ""
  let_expr Instr.exec cmd := ← whnf instr | return ""
  return (getStringValue? (← whnf (← mkAppM ``statementSite #[cmd]))).getD ""

/-- Continue through silent lexical frames, checking the payload and
exception policy separately. Preserve unrelated proof obligations. -/
elab "cpp_boundary" : tactic => focus do
  evalTactic (← `(tactic| (
    refine beginMain rfl ?_
    repeat cpp_boundary_step)))
  let loc ← withMainContext do site (← instantiateMVars (← getMainTarget))
  evalTactic (← `(tactic| (
    try
      apply Path.raise
      case arg => cpp_boundary_read
      case ty => rfl
      case runtime => lifetime_eq
      case alloc => cpp_ctor_eq
      case allowed => lifetime_eq
      repeat cpp_boundary_step
      first
        | (apply Path.blocked
           case payload => cpp_ctor_eq)
        | (apply Path.handled
           case payload => cpp_ctor_eq
           case response => cpp_boundary_handler)
    all_goals try rfl)))
  for g in ← getUnsolvedGoals do
    let role := match (← g.getTag).eraseMacroScopes with
      | .str _ "policy" => "exceptionPolicy"
      | .str _ "value" => "throwValue"
      | _ => "propagation"
    let tag := Name.mkSimple role
    g.setTag (if loc.isEmpty then tag else tag ++ Name.mkSimple loc)

end Theseus.Framework.Boundary
