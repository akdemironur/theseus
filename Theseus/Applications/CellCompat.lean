import Theseus.Applications.CellContract
import Theseus.Framework.Parallel
import Theseus.Library.Concurrent.CellSyntax

/-! Recover the launch interfaces from the generic rules. Only this
compatibility layer depends on the old wrapper syntax and caller model. -/
namespace Theseus.Applications.Protected
open Framework Library.Concurrent

def layout (loc : Guard.Loc) (n : Int) : Scoped.Layout Unit :=
  let c := Cell.source loc n
  let call := Cell.workerCall loc
  { id := Cell.site.id, name := "bump"
    initLoc := statementSite c.pre.head!
    retLoc := statementSite c.post.head!
    sync := c.sync, scripts := c.scripts
    atOp := fun _ _ => ⟨Cell.parameter.id,call.info,
      match call with | .call _ _ [arg] => arg.info | _ => call.info⟩ }

def resources := Scoped.resources Cell.site.id

theorem method {p : Program} {loc : Guard.Loc} {n : Int} (spec : Cell.Spec p) :
    Implements p (Cell.source loc n).toInterface (Cell.model n) resources :=
  Scoped.method (id := Cell.site.id) (n := n) (name := "bump")
    (layout loc n).atOp spec signed

def post (n : Int) (_ : Log Unit Int) (z : Int) := z = effect (effect n)

theorem verify {p : Program} {loc : Guard.Loc} {n : Int}
    (entry : Cell.Entry p loc n) (ok : Logic.Fits n) (spec : Cell.Spec p) :
    Verified p (Cell.source loc n) (Cell.model n) resources (post n) :=
  Scoped.verify (d := layout loc n) (f := effect) (n := n)
    entry.entry ok (method (loc := loc) (n := n) spec) (fun _ _ => rfl)

theorem reject_overflow : ¬ post 2147483646 [] (2147483646 + 2) := by
  unfold post effect
  decide

end Theseus.Applications.Protected
