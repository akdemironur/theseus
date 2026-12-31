import Theseus.Framework.Inspect
import Theseus.Framework.FieldSteps
import Theseus.Library.Unique.Asset

/-! Proof clients work independently of generated programs, replay, and
the step checker used for refutations. -/
open Theseus Framework

run_cmd do
  for mod in (← Lean.getEnv).header.moduleNames do
    if [`Theseus.Framework.Counterexample, `Theseus.Applications, `Theseus.Terminal,
        `Theseus.Trial, `Theseus.ProofAudit, `Theseus.Frontend].any (·.isPrefixOf mod) then
      throwError "Unexpected implementation import in proof client: {mod}"

private def target : Func := ⟨"test", [], .void, .block [], true⟩
example : accepted (definition { funcs := [target] } "test") = true := rfl
example : accepted (definition { funcs := [target] } "absent") = false := rfl
example : accepted (definition { funcs := [target, target] } "test") = false := rfl
example : accepted (do
    let d ← definition { funcs := [target] } "test"
    d.check ⟨[], .int, true, false⟩) = false := rfl

open Buffer.Scalar.Witness in
example (xs : List Int) : Buffer.Direct.intArray (caller xs) base xs :=
  Buffer.Direct.witness xs

-- Both loop proof formats retain the position of the next command.
private def line : Stmt := .eval (.lit ⟨.int, .prvalue, "test.cpp:8:3"⟩ 7)

open Lean Elab Tactic in
elab "expectSite " role:str : tactic => withMainContext do
  let n : VC.Inspect.Node := { id := ⟨`call, [0]⟩, goal := ← getMainGoal }
  let report ← VC.Inspect.describe n
  unless report.getObjValD "first" == toJson "test.cpp:8:3" &&
      (report.getObjValD "details").getObjValD "role" == toJson role.getString do
    throwError "Unexpected proof site: {report}"

example (p : Program) (c : Buffer.Input) (q : Buffer.PostState)
    (h : Buffer.Direct.Runs p c [] 2 [] [line] q) : Buffer.Direct.Runs p c [] 2 [] [line] q := by
  expectSite "mutable commands"
  exact h

example (p : Program) (c : Buffer.Scalar.View) (q : Buffer.Env → Nat → Prop)
    (h : Buffer.Scalar.Run p c [] 2 [line] q) : Buffer.Scalar.Run p c [] 2 [line] q := by
  expectSite "read-only commands"
  exact h

/-! Public indexed rules. A single allocation can contain a readable
element and a live but indeterminate neighbor. -/
open Theseus Theseus.Logic Iris Iris.BI
local bi (IProp CppGF)
namespace IndexedExamples
open Theseus.Logic.Indexed

private def row : Block :=
  { storage := .auto, ty := some .int, size := 2, fill := .uninit,
    cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num 11) }
private def m : Memory := {blocks := #[none, some row]}

private theorem left : Slot m ⟨1,0⟩ row 0 .int .live (.num 11) :=
  ⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,trivial,rfl⟩

private theorem right : Slot m ⟨1,1⟩ row 0 .int .live .uninit :=
  ⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl⟩

example : m.load (.loc ⟨1,1⟩) = .error (.ub "read of indeterminate value") :=
  right.uninitialized

example : ∃ out, m.write (.loc ⟨1,1⟩) (.num 29) = .ok out ∧
    out.load (.loc ⟨1,0⟩) = .ok (.num 11) ∧ out.load (.loc ⟨1,1⟩) = .ok (.num 29) := by
  obtain ⟨_,h⟩ := right.frame left (by decide) (.num 29)
  exact ⟨_,right.write _,h.load (by simp),
    (right.after (w := .num 29) trivial).load (by simp)⟩

example (γ : GName) :
    heap γ m ∗ cell γ ⟨1,1⟩ 0 .int .live .uninit ∗ integer γ ⟨1,0⟩ 0 11 ⊢ |==>
    (heap γ (put m ⟨1,1⟩ row (.num 29)) ∗ integer γ ⟨1,1⟩ 0 29 ∗ integer γ ⟨1,0⟩ 0 11) :=
  Indexed.write_frame (w := .num 29) right trivial _

-- A scalar fragment cannot be combined with a second typed fragment,
-- even if the second claims a different type or generation.
example (γ : GName) (a : Addr) (g n : Nat) :
    point γ a g 11 ∗ cell γ a n (.ptr .int) .reserved .uninit ⊢ False := by
  iintro ⟨X,Y⟩
  ihave X := of_point $$ X
  unfold integer
  iapply Indexed.exclusive $$ [$X $Y]

example (γ : GName) :
    heap γ m ∗ integer γ ⟨1,0⟩ 1 11 ⊢ False :=
  Indexed.wrong_generation (b := row) rfl (by decide)

end IndexedExamples

open Library.Unique in
example (γ : GName) (j : Nat) (x y : Int) :
    asset γ (some (j,x)) ∗ asset γ (some (j,y)) ⊢ False :=
  asset.exclusive
