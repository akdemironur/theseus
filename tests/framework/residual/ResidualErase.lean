import CommandCost
import ResidualPrograms
import Theseus.Framework.InvokePlan
import Theseus.Framework.Projection

/-! Closed source selection with open array contents. Only the initial
dispatch executes the loop statement. Subsequent tests are reached by
the back edge. Every active branch enters the selected lexical block. -/
noncomputable section
namespace ResidualCases.Erase
open Theseus Framework Framework.Buffer Framework.Residual Logic Logic.Indexed
open InvokeCases Iris Iris.BI
local bi (IProp CppGF)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def target := cpp_select% (definition erase "_Z9clear_allPii")
def data := cpp_select% (Part.formal target.fn 0)
def count := cpp_select% (Part.formal target.fn 1)
def sweep := cpp_select% (Part.statement target.fn.body 0)
def test := cpp_select% (Part.test sweep)
def body := cpp_select% (Part.statement sweep 0)
def commands := cpp_select% (Part.block body)
def headSite : Site := ⟨target.key,0,[0],.loop⟩
def bodySite : Site := ⟨target.key,0,[0,1],.block⟩

def yes := loopBody test body .skip
def back := loopTest test body .skip

def Guard : Prop :=
  ∀ {m : Memory} {k : Code} {vs : Stack} {v : Value} {b : Bool}
    {P : Logic.Assertion} {w : Word} {Φ : Post},
    Eval erase test m v m → truth v = .ok b →
    (P ⊢ wp erase (.live ((if b then yes else []) ++ k) vs m) w Φ) →
    P ⊢ wp erase (.live (.exec sweep :: k) vs m) w Φ

def Enter : Prop :=
  ∀ {m : Memory} {k : Code} {vs : Stack} {P : Logic.Assertion} {w : Word} {Φ : Post},
    (P ⊢ wp erase (.live (commands.map Instr.exec ++ .leave :: k) vs m.enter) w Φ) →
    P ⊢ wp erase (.live (.exec body :: k) vs m) w Φ

/-- Selection and outgoing execution are recomputed at each direct site.
The observation check retains the exact caller word. -/
theorem interpreted {q : Site} {i : Nat} {s : Stmt} {m : Memory} {k : Code} {vs : Stack}
    {t : State} (atSite : eraseSites[i]? = some q) (src : statement erase q = some s)
    (out : interpret erase eraseSites i k vs m = some [t])
    (silent : RollbackTrace.observe (.live (.exec s :: k) vs m) t = []) :
    To erase (.live (.exec s :: k) vs m) t := by
  simp only [interpret,atSite,Option.bind_some,src,Option.map_some] at out
  exact Segment.one (Option.some.inj out) silent

cost_theorem directGuard : Guard := by
  intro m k vs v b P w Φ read choice tail
  apply To.wp (interpreted (i := 0) (q := headSite) (s := sweep)
    (t := .live (back ++ k) vs m) rfl rfl rfl rfl)
  exact (read _ _).wp ((To.choose choice).wp tail)

cost_theorem directEnter : Enter := by
  intro m k vs P w Φ tail
  exact (interpreted (i := 1) (q := bodySite) (s := body)
    (t := .live (commands.map Instr.exec ++ .leave :: k) vs m.enter)
    rfl rfl rfl rfl).wp tail

cost_theorem tableGuard : Guard := by
  intro m k vs v b P w Φ read choice tail
  exact applyGuard (i := 0) (q := headSite) (s := sweep) (yes := yes) (no := [])
    eraseBuilt rfl rfl rfl read choice tail

cost_theorem tableEnter : Enter := by
  intro m k vs P w Φ tail
  exact applyRow (i := 1) (q := bodySite) (s := body) (r := .enter (commands.map Instr.exec))
    eraseBuilt rfl rfl rfl tail

def entry (initial : Bool) : Code := if initial then [.exec sweep] else back

theorem dispatch (start : Guard) (initial : Bool) {m : Memory} {k : Code} {vs : Stack}
    {v : Value} {b : Bool} {P : Logic.Assertion} {w : Word} {Φ : Post}
    (read : Eval erase test m v m) (choice : truth v = .ok b)
    (tail : P ⊢ wp erase (.live ((if b then yes else []) ++ k) vs m) w Φ) :
    P ⊢ wp erase (.live (entry initial ++ k) vs m) w Φ := by
  cases initial with
  | true => exact start read choice tail
  | false => exact (read _ _).wp ((To.choose choice).wp tail)

def locals (c : Input) (j : Nat) := [] :: args data.id count.id c.base j
abbrev state (xs : List Int) (j : Nat) := (Invoke.suffix 0).image xs j

theorem evaluates (c : Input) (xs : List Int) (j : Nat) :
    Read erase c (locals c j) (state xs j) test (boolean (decide (0 < j))) := by
  cpp_range_run

theorem writes (c : Input) (xs : List Int) (j : Nat)
    (small : xs.length ≤ 2147483647) (bound : j+1 ≤ xs.length) :
    Runs erase c ([] :: locals c (j+1)) 2 (state xs (j+1)) commands
      (fun env n ys => env = [] :: locals c j ∧ n = 2 ∧ ys = state xs j) := by
  cpp_range_run
  · rw [Invoke.Countdown.width]
    omega
  · refine ⟨?_,rfl,(Invoke.suffix 0).step xs j bound⟩
    rw [show (↑(j+1 : Nat) : Int) - 1 = ↑j by omega]
    rfl

end ResidualCases.Erase
end
