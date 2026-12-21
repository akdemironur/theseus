import tests.framework.diagnostics.Site
import Theseus.Framework.Spatial
import Theseus.Logic.Scalar
import Theseus.Library.Tutorial.Library
import Moved

/-! The same public reference function before and after a source move.
    The cut is the entire operand of the return, after the store. -/
noncomputable section
namespace Theseus.Tests.MovedRead
open Framework Logic Logic.Indexed Library.Tutorial Diagnostics Diagnostics.DiagnosticSite
open Iris Iris.BI
local bi (IProp CppGF)

set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

def original := cpp_select% (definition library "_Z5awardRi")
def relocated := cpp_select% (definition shifted "_Z5awardRi")
def prior := atExpr original [1,0]
def moved := atExpr relocated [1,0]
def priorAt : Bound original ``original [1,0] 0 prior := bind original ``original [1,0] 0 rfl rfl
def movedAt : Bound relocated ``relocated [1,0] 0 moved := bind relocated ``relocated [1,0] 0 rfl rfl

theorem identities :
    original.key = relocated.key ∧ original.signature = relocated.signature ∧
    original.fn.params = [⟨"d0",.int,true⟩] ∧ relocated.fn.params = original.fn.params ∧
    prior.info.atLoc = "examples/library/award.hpp:5:10" ∧
    moved.info.atLoc = "tests/framework/diagnostics/moved.hpp:7:10" ∧
    prior ≠ moved := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun same => ?_⟩
  exact (by decide : "examples/library/award.hpp:5:10" ≠
    "tests/framework/diagnostics/moved.hpp:7:10") (congrArg (fun e => e.info.atLoc) same)

variable {p : Program} {root : Definition p} {name : Lean.Name}
  {path : List Nat} {position : Nat} {e : Expr} {γ : GName} {m : Memory}
  {a : Addr} {g : Nat} {x y : Int} {P F : Assertion} {Q : Ensures}

/-- Transport the actual expression subgoal through its native source certificate. -/
theorem selectSite (s : Bound root name path position e)
    (step : ∀ operand, Occurrence.At p ⟨name,path⟩ root.key root.signature position (.expr operand) →
      Expression γ p operand m P Q) : Expression γ p e m P Q := step e s.certificate

theorem resolve (s : Bound root name path position e) {operand : Expr}
    (atOperand : Occurrence.At p ⟨name,path⟩ root.key root.signature position (.expr operand)) :
    operand = e :=
  Occurrence.Node.expr.inj (atOperand.unique s.certificate)

/-- Preserve the caller frame and the exact live ticket, memory and event sequence. -/
def observed (γ : GName) (m : Memory) (a : Addr) (g : Nat) (x y : Int) (F : Assertion) : Ensures :=
  fun exit out ev => iprop((⌜exit = .value (.num y) ∧ out = m ∧ ev = []⌝ ∗ integer γ a g x) ∗ F)

theorem read {id : String} (readOnly : Source.Reads p (Source.single id x) e y)
    (lookup : m.lookup id = .ok (.loc a)) (own : Take P (integer γ a g x) F) :
    Expression γ p e m P (observed γ m a g x y F) := by
  intro k vs
  refine Take.rule (A := fun exit out ev => iprop(
    ⌜exit = .value (.num y) ∧ out = m ∧ ev = []⌝ ∗ integer γ a g x)) ?_ own (fun _ _ _ => .rfl)
  apply Rule.inspect Indexed.agreement
  rintro ⟨b,live⟩
  have run := readOnly m (by
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨a,lookup,live.load (by intro bad; cases bad)⟩)
  refine Rule.lift (out := m) (exit := .value (.num y)) (run k vs) ?_
  iintro ⟨W,H⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl⟩

theorem priorRule (lookup : m.lookup "d0" = .ok (.loc a))
    (safe : Fits (x*2)) (own : Take P (integer γ a g x) F) :
    Expression γ library prior m P (observed γ m a g x (x*2) F) := by
  refine read ?_ lookup own
  exact Source.Reads.mul rfl ⟨rfl,rfl,rfl⟩ .param (.lit rfl) safe

theorem movedRule (lookup : m.lookup "d0" = .ok (.loc a))
    (safe : Fits (x*2)) (own : Take P (integer γ a g x) F) :
    Expression γ shifted moved m P (observed γ m a g x (x*2) F) := by
  refine read ?_ lookup own
  exact Source.Reads.mul rfl ⟨rfl,rfl,rfl⟩ .param (.lit rfl) safe

#print axioms identities
#print axioms selectSite
#print axioms resolve
#print axioms read
#print axioms priorRule
#print axioms movedRule

end Theseus.Tests.MovedRead
