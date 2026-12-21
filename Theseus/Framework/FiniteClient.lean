import Theseus.Framework.FiniteAPI

/-! Open contract-only clients for a single canonical cell. Follow
    direct calls through the supplied public table, carrying the next
    model state. Physical lookup, argument identity, room, generation
    and result storage remain premises of Main.call and Resume.call. -/
namespace Theseus.Framework.Finite
open Logic

def Model.select {S A : Type} (m : Model S A) (key : String) : Option A :=
  m.actions.find? (fun a => refName (m.name a) == key)

private def nextCall : List Stmt → Option String
  | .seq [.decl _ (.call _ key [.var ..])] :: _ => some key
  | _ => none

/-- Discharging the final scope fact by evaluating retirement can
    repeatedly expand the entire store. Every retirement keeps the
    scope stack, including the member-storage exception. -/
private theorem preserved (xs : List Nat) (m : Memory) :
    (xs.foldl (fun (mem : Memory) (id : Nat) =>
      match mem.blocks[id]? with
      | some (some {storage := .member, ..}) => mem
      | _ => mem.expire id) m).scopes = m.scopes := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    split <;> rfl

theorem outer {m : Memory} {s : Scope} (one : m.scopes = [s,{}]) : m.leave.actions = [] := by
  have endScopes : m.leave.scopes = [{}] := by
    unfold Memory.leave
    rw [one]
    exact preserved s.owned {m with scopes := [{}]}
  simp [Memory.actions,endScopes,Memory.interleaveExits]

open Lean Meta Elab Tactic

private def commands (contract : Term) : TacticM Unit := withMainContext do
  let h ← Term.elabTerm contract none
  let_expr Interface _ _ m _ := ← inferType h
    | throwError "expected a public finite interface"
  let finish ← mkAppM ``refName #[← mkAppM ``Model.release #[m]]
  let mut state ← mkAppM ``Model.initial #[m]
  for _ in [:64] do
    let goal ← instantiateMVars (← getMainTarget)
    let_expr Source.Resume _ _ _ _ _ _ ss _ := goal
      | throwError "expected a resumed reference client"
    let_expr Option.some _ key := ← whnf (← mkAppM ``nextCall #[ss])
      | throwError "expected a public action or release"
    let s ← Term.exprToSyntax state
    if ← isDefEq key finish then
      evalTactic (← `(tactic| cpp_use (Table.release $contract $s (by decide +kernel))))
      return
    let_expr Option.some _ a := ← whnf (← mkAppM ``Model.select #[m,key])
      | throwError "missing public operation for {key}"
    let op ← Term.exprToSyntax a
    evalTactic (← `(tactic| cpp_use (Table.step $contract $op (by decide +kernel) $s (by decide +kernel))))
    let pair ← mkAppM ``Model.next #[m,a,state]
    state ← reduce (← mkAppM ``Prod.fst #[pair])
  throwError "finite client budget exhausted before release"

elab "cpp_client" " finite " " using " contract:term : tactic => focus do
  evalTactic (← `(tactic| (cpp_main; cpp_local cell; cpp_use (Table.create $contract))))
  commands contract
  evalTactic (← `(tactic| (
    cpp_recover kept
    apply Source.Finish.ret
    case outer => exact outer rfl
    focus repeat' cpp_read_step
    all_goals first | rfl | (unfold Fits; decide +kernel))))

end Theseus.Framework.Finite
