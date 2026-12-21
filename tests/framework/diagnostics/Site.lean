import tests.framework.diagnostics.Probe
import Theseus.Framework.Occurrence
import Theseus.Framework.SelectionMode

/-! Bind each probe to a checked lookup and a structural expression path.
The fallback expression cannot produce a Bound proof on a missing path. -/
namespace Theseus.Tests.Diagnostics.DiagnosticSite
open Framework
variable {p : Program}

def atExpr (root : Definition p) (path : List Nat) : Expr :=
  match (Occurrence.Node.stmt root.fn.body).atPath path with
  | some (.expr e) => e
  | _ => default

structure Bound (root : Definition p) (name : Lean.Name) (path : List Nat)
    (position : Nat) (site : Expr) where
  certificate : Occurrence.At p ⟨name,path⟩ root.key root.signature position (.expr site)
  selected : certificate.decl = root

def bind (root : Definition p) (name : Lean.Name) (path : List Nat) (position : Nat)
    (found : p.funcs[position]? = some root.fn)
    (resolved : (Occurrence.Node.stmt root.fn.body).atPath path = some (.expr (atExpr root path))) :
    Bound root name path position (atExpr root path) :=
  ⟨⟨root,rfl,found,rfl,resolved⟩,rfl⟩

theorem authentic {root : Definition p} {name : Lean.Name} {path : List Nat} {position : Nat}
    {site : Expr} (s : Bound root name path position site) :
    p.funcs[position]? = some root.fn ∧
    (Occurrence.Node.stmt root.fn.body).atPath path = some (.expr site) :=
  ⟨s.selected ▸ s.certificate.selected, s.selected ▸ s.certificate.resolves⟩

#print axioms authentic
end Theseus.Tests.Diagnostics.DiagnosticSite
