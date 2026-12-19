import Theseus.Library.Mini.Automatic
import Theseus.Library.Mini.PlanModel
import Theseus.Library.Catch
import Theseus.Library.Method

/-! A temporary vector for copy or move growth. Its capacity is positive.
The ninth new slot is either a live table or the integer exception. Only
successful construction schedules the vector destructor. -/
namespace Theseus.Library.Mini

structure Growth where
  f : Fresh
  r : Plan
  cap : Nat

namespace Growth
open Logic Theseus.Library.Dynamic Dynamic.Rollback

variable (g : Growth)

def stmt (i : Info) (ref bound : Expr) :=
  Stmt.seq [.decl g.f.binding (.construct i tableCtorName [ref,bound])]

def table := g.f.bs.size+8
def state : State := ⟨g.r,g.table,[],g.cap⟩
def ex := Catch.object g.table

def failed (g : Growth) := install (Method.padded g.f.before 8) (errorBlock 71)
def retired (g : Growth) := {g.failed with scopes := g.f.named :: g.f.rest}

def exception (g : Growth) :=
  install (Method.padded (⟨g.f.bs,g.f.rest⟩ : Memory) 8) (errorBlock 71)

structure Created (out : Memory) : Prop where
  scopes : out.scopes = g.f.scheduled :: g.f.rest
  runtime : out.constantFloor = none
  size : out.blocks.size = g.f.bs.size+9
  retired : ∀ j, g.f.bs.size+5 ≤ j → j < g.table → out.blocks[j]? = some none
  other : ∀ j, j < g.f.bs.size → ¬g.r.owns j → out.blocks[j]? = g.f.bs[j]?

theorem Created.lookup {g : Growth} {out : Memory} (h : g.Created out) :
    out.lookup g.f.id = .ok (.loc g.f.site.loc) := by
  simp [Memory.lookup,h.scopes,Fresh.scheduled,Memory.schedule,Fresh.named,List.lookup]
  rfl

end Growth
end Theseus.Library.Mini
