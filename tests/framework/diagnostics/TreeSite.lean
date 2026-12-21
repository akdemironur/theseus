import tests.framework.diagnostics.Site
import Theseus.Framework.RangeRules
import Theseus.Framework.TreeStack
import TreeLibrary

/-! Read the right child at cells[root + 1]. The left child already
    occupies the first free stack slot, so the proof needs a table read
    in the arena *after* that push. -/
namespace Theseus.Tests.Diagnostics.TreeSite
open Framework Framework.Buffer Framework.Tree TreeInput

def root := cpp_select% (definition library "_Z10visit_treePii")
def site := DiagnosticSite.atExpr root [3,1,3,1,2,0,1]
def binding : DiagnosticSite.Bound root ``root [3,1,3,1,2,0,1] 0 site :=
  DiagnosticSite.bind root ``root [3,1,3,1,2,0,1] 0 rfl rfl

def subscript := DiagnosticSite.atExpr root [3,1,3,1,2,0,1,0]
def base := DiagnosticSite.atExpr root [3,1,3,1,2,0,1,0,0]
def indexExpr := DiagnosticSite.atExpr root [3,1,3,1,2,0,1,0,1]
theorem selected :
    site = .cast site.info "LValueToRValue" (.binary subscript.info "[]" base indexExpr) := rfl

def target (c : Input) (env : Env) (xs : List Int) (child : Int) : Prop :=
  Read library c env xs site (.num child)

section
attribute [local cpp_vc_rule] Read.atIndex
#cpp_probe_vc site : ∀ (c : Input) (env : Env) (xs : List Int) (k : Nat) (z child : Int),
  Read library c env xs base (.ptr c.base) →
  Read library c env xs indexExpr (.num z) →
  z = ↑(k+1) → target c env xs child
end

section
#cpp_probe_vc site : ∀ (c : Input) (env : Env) (xs : List Int) (k : Nat) (z child : Int),
  Read library c env xs base (.ptr c.base) →
  Read library c env xs indexExpr (.num z) →
  z = ↑(k+1) → xs[k+1]? = some child → target c env xs child
end

section
attribute [local cpp_vc_rule] Read.atIndex
#cpp_probe_vc site : ∀ (c : Input) (env : Env) (xs : List Int) (k : Nat) (z child : Int),
  Read library c env xs base (.ptr c.base) →
  Read library c env xs indexExpr (.num z) →
  z = ↑(k+1) → xs[k+1]? = some child → target c env xs child

theorem repaired (c : Input) (env : Env) (xs : List Int) (k : Nat) (z child : Int)
    (ptr : Read library c env xs base (.ptr c.base))
    (idx : Read library c env xs indexExpr (.num z))
    (pos : z = ↑(k+1)) (hit : xs[k+1]? = some child) :
    target c env xs child := by cpp_apply_vc
end

theorem afterLeft {t l r : Tree.Shape} {k : Nat} {tasks : List Tree.Task}
    (c : Input) (env : Env) (z : Int)
    (row : Located t ⟨.fork l r,k⟩)
    (room : (left l k :: tasks).length ≤ capacity t)
    (ptr : Read library c env (arena t (left l k :: tasks)) base (.ptr c.base))
    (idx : Read library c env (arena t (left l k :: tasks)) indexExpr (.num z))
    (pos : z = ↑(k+1)) :
    target c env (arena t (left l k :: tasks)) (right l r k).link :=
  repaired c env _ k z _ ptr idx pos (row.read (stackSize room)).2

#print axioms repaired
#print axioms afterLeft
end Theseus.Tests.Diagnostics.TreeSite
