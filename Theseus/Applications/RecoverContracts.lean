import Theseus.Applications.AttemptAt
import Theseus.Library.Guard.Library
import Theseus.Applications.RestoreContracts

/-!
Discharge the header once for *every* direct main body. A call site
instantiates this parameter after native linking, by checking equality
of the entire translation unit, including names and source locations.
-/
noncomputable section
namespace Theseus.Applications.Restoration.Header
open Logic Logic.Guard Framework Iris Iris.BI
local bi (IProp CppGF)

variable (body : Stmt)

def unit : Program :=
  { Library.Guard.library with
    funcs := Library.Guard.library.funcs ++ [⟨"main",[],.int,body,false⟩] }

def mainOf (p : Program) := (p.funcs.getLast?.getD default).body

def first : Stmt :=
  match (cpp_select% (definition (unit body) fn)).fn.body with
  | .block (st :: _) => st
  | _ => .skip

def cleanup := (cpp_select% (destructor (cpp_select% (layout (unit body) "Restore")))).val

def Build : Prop :=
  ∀ γ c n a b k vs,
    Action γ (unit body) (.live (.exec (first body) :: k) vs (entering c n a b).enter)
      (entering c n a b).enter (point γ x c.generation n)
      k vs .fall (constructed c n a b) []
      iprop(point γ x c.generation n ∗ guardOwn γ (constructed c n a b) n)

def Release : Prop :=
  ∀ γ c n a b v u k vs,
    Action γ (unit body) (.live (.destroy dtor (.loc obj) :: k) vs (owed c n a b v u))
      (owed c n a b v u)
      iprop(point γ x c.generation v ∗ guardOwn γ (owed c n a b v u) n)
      k vs .fall (destroyed c n a b v u) [event] (point γ x c.generation n)

end Theseus.Applications.Restoration.Header
