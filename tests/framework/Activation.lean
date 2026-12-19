import Theseus.Framework.ActivationMode
import SelectMax

open Theseus Theseus.Logic Theseus.Framework Iris Iris.BI
namespace checks
local bi (IProp CppGF)

def adjustEntry := cpp_select% (select selectmax_declarations (.free "adjust"))
def increase := cpp_select% (select selectmax_declarations (.free "increase"))

/-- A new integer with no other caller state. Both the argument copy
and the contracted call's result must be retired on each branch. -/
def cell (n : Int) :=
  (({} : Memory).reserve .auto 1 [.num n] .uninit (some .int)).toOption.getD ({},Addr.null)

def output (n : Int) :=
  {(cell n).1 with blocks := ((cell n).1.blocks.push none).push none}

def answer (γ : GName) (n floor : Int) : Ensures :=
  fun e out trace => iprop(
    ⌜e = .value (.num (if n+1 > floor then n+1 else floor)) ∧
      out = output (n+1) ∧ trace = []⌝ ∗ point γ (cell n).2 0 (n+1))

def AdjustSpec : Prop :=
  ∀ γ i order args k vs n floor,
    gather order args = ([.num floor,.loc (cell n).2],vs) →
    Fits n → Fits floor → Fits (n+1) →
    Call γ selectmax i adjustEntry.key order args (cell n).1 (point γ (cell n).2 0 n)
      k vs (answer γ n floor)

theorem adjustOpen (step : ∀ n, Fits (n+1) → RefEffect selectmax increase.key n (n+1)) :
    AdjustSpec := by
  intro γ i order args k vs n floor gathered _ _ room
  cpp_scope gathered [step n room]

theorem adjustChecked : AdjustSpec := by
  apply adjustOpen
  intro n room
  have write : Write selectmax "increase" n (n+1) (n+1) := by cpp_verify
  exact write.spec

/-- Manual execution up to the fork. Each resume handles just its branch. -/
theorem adjustPaused (step : ∀ n, Fits (n+1) → RefEffect selectmax increase.key n (n+1)) :
    AdjustSpec := by
  intro γ i order args k vs n floor gathered _ _ room
  cpp_scope_enter gathered
  cpp_scope_step [step n room]
  cpp_scope_step
  cpp_scope_resume
  cpp_scope_resume

/--
error: tests/framework/select_max.hpp:6:16: missing applicable contract
-/
#guard_msgs in
example (step : ∀ n, Fits (n+1) → RefEffect selectmax increase.key n (n+1)) :
    AdjustSpec := by
  intro γ i order args k vs n floor gathered _ _ room
  cpp_scope_enter gathered
  cpp_scope_step

/--
error: tests/framework/select_max.hpp:6:16: multiple applicable contracts
-/
#guard_msgs in
example (step : ∀ n, Fits (n+1) → RefEffect selectmax increase.key n (n+1)) :
    AdjustSpec := by
  intro γ i order args k vs n floor gathered _ _ room
  cpp_scope_enter gathered
  cpp_scope_step [step n room, step n room]

/--
error: unsolved goals
case tail.tail.next.onTrue.clean.«tests/framework/select_max.hpp:8:12».post.pureFact.left
step : ∀ (n : Int), Fits (n + 1) → RefEffect selectmax increase.key n (n + 1)
γ : GName
i : Info
order : List Nat
args : Stack
k : Code
vs : Stack
n floor : Int
gathered : gather order args = ([Value.num floor, Value.loc (cell n).snd], vs)
room : Fits (n + 1)
path✝ : n + 1 > floor
⊢ Exit.value (Value.num (n + 1)) = Exit.value (Value.num floor)
-/
#guard_msgs in
example (step : ∀ n, Fits (n+1) → RefEffect selectmax increase.key n (n+1))
    (γ : GName) (i : Info) (order : List Nat) (args : Stack) (k : Code) (vs : Stack)
    (n floor : Int) (gathered : gather order args = ([.num floor,.loc (cell n).2],vs))
    (room : Fits (n+1)) :
    Call γ selectmax i adjustEntry.key order args (cell n).1 (point γ (cell n).2 0 n)
      k vs (fun e out events => iprop(
        ⌜e = .value (.num floor) ∧ out = output (n+1) ∧ events = []⌝ ∗
          point γ (cell n).2 0 (n+1))) := by
  cpp_scope gathered [step n room]

end checks
