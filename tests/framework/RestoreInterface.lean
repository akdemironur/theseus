import Theseus.Applications.RestoreActivatedLink
import Theseus.FixturePrograms
import Theseus.Applications.RestoreLink
import Theseus.Logic.GuardActions

open Theseus Theseus.Logic

namespace RestoreInterface

open Applications.Restoration

example : Guard.Constructor = Constructor := rfl
example : Guard.Destructor = Destructor := rfl
example : Guard.ConstructorSpec = ConstructorSpec := rfl
example : Guard.DestructorSpec = DestructorSpec := rfl
example : Guard.Constructor := constructor_body
example : Guard.Destructor := destructor_body
example : Guard.Constructor → Guard.ConstructorSpec := constructor_spec
example : Guard.Destructor → Guard.DestructorSpec := destructor_spec
example : Guard.ConstructorSpec → Guard.DestructorSpec → BumpSpec restore → Guard.AttemptSpec :=
  openAttempt
example : Guard.AttemptSpec := attempt_verified
example : Guard.ConstructorSpec → Guard.DestructorSpec → BumpSpec restore → Guard.AttemptSpec :=
  openActivated
example : Guard.AttemptSpec := activated

end RestoreInterface

namespace RouteTests
open Theseus Theseus.Framework Theseus.Logic

def caller := cpp_select% (definition reference "main")
def init := match caller.fn.body with | .block (_::s::_) => s | _ => .skip
def use := cpp_select% (callLocal init)
def callee := cpp_select% (definition reference use.key)
def referent := match use.arg with | .var _ id => id | _ => ""
def integer (n : Int) (name : Option String := none) : Block :=
  {storage := .auto,size := 1,ty := some .int,localDecl := name,
   fill := .uninit,cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num n)}
def input (n : Int) : Memory :=
  ⟨#[none,some (integer n referent)], [{names := [(referent,⟨1,0⟩)],owned := [1]}]⟩
def reserved (n : Int) :=
  ((input n).reserveLocal use.target).toOption.getD ({},Addr.null) |>.1

example (n : Int) (fits : Fits n) (room : n < 2147483647)
    (spec : BumpSpec reference) (γ : Iris.GName) (k : Code) (vs : Stack) :
    Action γ reference (.live (.exec init :: k) vs (input n)) (input n)
      (point γ ⟨1,0⟩ 0 n) (.initLocal use.info use.target ⟨2,0⟩ :: k) vs
      (.value (.num (n+1))) (reserved (n+1)) [] (point γ ⟨1,0⟩ 0 (n+1)) := by
  exact use.effect (slot := ⟨2,0⟩) (mid := reserved n) (b := integer n referent)
    (spec.applyAt fits room) rfl (by cpp_preserve) (Eval.var rfl)
    ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def instructions := match callee.fn.body with | .block ss => ss | _ => []

example (i : Info) (k : Code) (vs : Stack) (n : Int) :
    To reference (.live (.invoke i use.key [0] :: k) (.loc ⟨1,0⟩ :: vs) (reserved n))
      (.live (instructions.map Instr.exec ++ .leave :: .endCall use.key .int :: k) vs
        (bindRef (reserved n) callee.fn.params.head!.id ⟨1,0⟩).enter) :=
  callee.enterBlock (ss := instructions) rfl rfl rfl (args := [.loc ⟨1,0⟩]) rfl rfl

def fail := match (cpp_select% (definition Fixture.ordered "_ZN4GateC1Ei")).fn.body with
  | .seq [_,.block [.branch _ yes _]] => yes
  | _ => .skip

def thrown : Memory := ⟨#[none,some {integer 7 with storage := .exception}], [{}]⟩
def error : ExceptionObject := ⟨.int,.loc ⟨1,0⟩⟩

example (k : Code) (vs : Stack) (safe : escapesCleanup error k = false) :
    To Fixture.ordered (.live (.exec fail :: k) vs {})
      (.live (.propagate error :: k) vs thrown) := by
  apply throwBlock (out := thrown.enter) (v := error.loc) (n := 7)
  · exact Eval.lit
  all_goals first | exact safe | rfl

end RouteTests
