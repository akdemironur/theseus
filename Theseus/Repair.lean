import Theseus.RepairSyntax
import Theseus.CoreStraight
import Lean.Elab.Tactic.Decide

namespace Theseus.CoreLife.Repair
open Ledger

/-- Addresses here denote the indices returned by the two allocation
sites. No addresses are passed to the validator. -/
def address : Addr := ⟨(default : Memory).blocks.size,0⟩
def exceptionAddr : Addr := ⟨address.block + 2,0⟩
def ticket (g : Nat) : RollbackTrace.Ticket := ⟨address,g,"~X"⟩

def root (g : Nat) (ph : Phase) : Book :=
  { roots := [⟨ticket g,ph,[]⟩], entered := [(address,0)] }

def after (g : Nat) : Book := {entered := [(address,g),(address,0)]}

def object (g : Nat) (ph : Phase) : Block :=
  { storage := .auto, phase := ph, generation := g, localDecl := some "x",
    owedAt := if ph == .ended then some (if g == 0 then "throw" else "placement") else none,
    size := 1, ty := some ty, recordBytes := 1, fill := .uninit, cells := ∅ }

def exceptionBlock : Block :=
  { storage := .exception, size := 1, ty := some .int, fill := .uninit,
    cells := Std.TreeMap.ofList [(0,Value.num 7)] }

def owner : Scope :=
  { names := [("alias",address),("x",address)], owned := [address.block],
    exits := [("~X",.loc address)] }

def point (g : Nat) (bs : List Bool) : Point :=
  ⟨.live [.exec (attempts bs), .leave, .endCatch ⟨.int,.loc exceptionAddr⟩,
    .leave,.endCall "main" .int] []
    ⟨#[none,some (object g .ended),none,some exceptionBlock],[{},owner,{}]⟩, root g .ended⟩

def initialEvents : List Event :=
  [.registered (ticket 0) false,.explicit address 0,.retired address 0]

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

theorem arrived {p : Program} {s : State} {b : Book} {x : Point}
    (a : s = x.state) (d : b = x.book) : Straight p ⟨s,b⟩ [] x := by
  rw [a,d]
  exact .refl

/- A fast reflexivity tactic for symbolic machine terms. The guard
allows tactic backtracking. The kernel must still accept Eq.refl at
the original goal type, abstracting over all open variables. -/
open Lean Meta Elab Tactic in
scoped elab "local_eq" : tactic =>
  closeMainGoalUsing `local_eq fun goal _ => do
    let goal ← instantiateMVars goal
    let some (_,lhs,rhs) := goal.eq? | throwError "expected equality"
    unless Kernel.isDefEqGuarded (← getEnv) (← getLCtx) lhs rhs do
      throwError "not definitionally equal"
    withOptions (Elab.async.set · false) <| mkAuxTheorem goal (← mkEqRefl rhs)

local macro "quiet" : tactic =>
  `(tactic| (refine Straight.silent ?_ ?_ ?_ ?_ ?_ ?_ ?_
             · local_eq
             · local_eq
             · local_eq
             · local_eq
             · local_eq
             · local_eq))

theorem setup (xs : List Bool) :
    Straight (program xs) (start (program xs)) initialEvents (point 0 xs) := by
  unfold start
  repeat quiet
  refine Straight.front (u := [.registered (ticket 0) false])
    (d := {roots := [⟨ticket 0,.live,[]⟩]}) (w := [.explicit address 0,.retired address 0])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try local_eq
  repeat quiet
  refine Straight.front (u := [.explicit address 0]) (d := root 0 .destroying)
    (w := [.retired address 0]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try local_eq
  repeat quiet
  refine Straight.front (u := [.retired address 0]) (d := root 0 .ended)
    (w := []) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try local_eq
  repeat first | (refine arrived ?_ ?_ <;> local_eq) | quiet

end Theseus.CoreLife.Repair
