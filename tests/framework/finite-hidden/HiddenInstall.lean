import EntryLink
import HiddenTable
import Theseus.Framework.PublicEntry

namespace Theseus.Framework.Finite
open Logic

theorem Certified.hidden {S A : Type} (view : Contract S A) (states : List S) (code : S → Int)
    {h p : Program} {body : Stmt} {answer : Int}
    (full : Covers (view.install states code) h) (ln : Header.Linked h p)
    (selected : ExactEntry h p body)
    (library : ∀ {q : Program}, Header.Linked h q → Provider (view.install states code) q)
    (client : ∀ {q : Program}, PublicEntry q body → Hidden view q →
      VerifiedMain q (· = answer) (fun _ => False)) :
    Certified (view.install states code) h p answer :=
  Certified.project full ln selected library
    (fun start ops => client start (Hidden.pack ops))

macro "cpp_install_hidden " lib:term:arg " with " client:term:arg
    " [" view:term:arg ", " states:term:arg ", " code:term:arg "]" " entry " stmt:term:arg : tactic =>
  `(tactic| exact Certified.hidden $view $states $code (body := $stmt)
    (by unfold Covers; decide +kernel)
    (by constructor <;> first | rfl | decide +kernel)
    (by constructor <;> rfl) @$lib @$client)

end Theseus.Framework.Finite
