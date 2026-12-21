import HistoryInstall
import tests.framework.diagnostics.Probe

/-! Both releases use these exact source selections and read obligations.
    Instances select checked fallbacks even without a diagnostic rule. -/
namespace History.Registration
open Theseus Theseus.Framework Theseus.Library Observers

theorem chosenA : Selected a getBind fieldBind :=
  ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem chosenB : Selected shifted getLayout fieldLayout :=
  ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

def siteA : Occurrence.At Pair.histBind ⟨``getBind,[0,0,0]⟩ getBind.key getBind.signature
    2 (.expr a.expr) := chosenA.atReturn rfl ``getBind

def siteB : Occurrence.At Pair.histLayout ⟨``getLayout,[0,0,0]⟩ getLayout.key getLayout.signature
    1 (.expr shifted.expr) := chosenB.atReturn rfl ``getLayout

abbrev ReadA := ∀ {m : Memory} {s : Accumulator.Site} {n : Int},
  Accumulator.Ready m s n → ReadAt Pair.histBind a m s.loc (.num n)

abbrev ReadB := ∀ {m : Memory} {s : Unique.Site} {q : Unique.Point},
  OwnerDestroy.Ready m s q → ReadAt Pair.histLayout shifted m s.loc (Unique.ptr q)

class Solver (vc : Prop) : Prop where
  solve : vc

instance (priority := low) manualA : Solver ReadA := ⟨fun h => loadA h⟩
instance (priority := low) manualB : Solver ReadB := ⟨fun h => movedRead h⟩

structure Snapshot where
  rules : List Lean.Name
  first : Lean.Name
  second : Lean.Name
  deriving DecidableEq

open Lean Meta

/-- Take this snapshot at each consumer. Neither the labels nor the
    selected instance names are command arguments. -/
elab "getter_snapshot%" : term => do
  let rules := (← labelled `cpp_vc_rule).toList
  let resolve (claim : Name) : MetaM Name := do
    let result ← synthInstance (mkApp (mkConst ``Solver) (mkConst claim))
    let .const name [] := result | throwError "expected a single constant, got {result}"
    return name
  let first ← resolve ``ReadA
  let second ← resolve ``ReadB
  let row := Json.mkObj [("rules",toJson (rules.map Name.toString)),
    ("instances",toJson [first.toString,second.toString])]
  logInfo m!"{row.compress}"
  return mkApp3 (mkConst ``Snapshot.mk) (toExpr rules) (toExpr first) (toExpr second)

end History.Registration
