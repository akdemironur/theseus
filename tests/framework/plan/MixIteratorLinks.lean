import MixIteratorEager
import MixIteratorReplay
import MixIteratorStructural
import MixIteratorNormalized
import MixIteratorNamed
import MixIteratorJoin
import MixIteratorCheckedShare
import MixIteratorSharedJoin
import MixIteratorAll
import Theseus.Library.Mini.Implementation
import Theseus.Library.Mini.Links

/-! Only this stage supplies the concrete provider. All nine clients
    recover the ordinary pointer frame on the public header program. -/
noncomputable section
namespace IteratorJoin.Mix
open Theseus Framework Logic Logic.Indexed Library Library.Mini Iris Iris.BI
local bi (IProp CppGF)

abbrev Installed := ∀ {a : Input} {k : Code} {vs : Stack} {γ : GName}
    {ptr : Caller.Saved} {name : String} {i : Nat} {x : Item},
    Assumptions views a k → Saved a ptr name i x →
    Rule γ program (input a k vs) a.m iprop(own views γ a ∗ ptr.rights γ) k vs
      (savedResult views γ a ptr name i x)

theorem linkEager : Installed := fun {_ _ _ _ _ _ _ _} h ok =>
  canonical (runEager (implementation Library.Mini.linked) h ok)

theorem linkReplay : Installed := fun {_ _ _ _ _ _ _ _} h ok =>
  canonical (runReplay (implementation Library.Mini.linked) h ok)

theorem linkStructural : Installed := fun {_ _ _ _ _ _ _ _} h ok =>
  canonical (runStructural (implementation Library.Mini.linked) h ok)

theorem linkNormalized : Installed := fun {_ _ _ _ _ _ _ _} h ok =>
  canonical (runNormalized (implementation Library.Mini.linked) h ok)

theorem linkNamed : Installed := fun {_ _ _ _ _ _ _ _} h ok =>
  canonical (runNamed (implementation Library.Mini.linked) h ok)

theorem linkJoin : Installed := fun {_ _ _ _ _ _ _ _} h ok =>
  canonical (runJoin (implementation Library.Mini.linked) h ok)

theorem linkCheckedShare : Installed := fun {_ _ _ _ _ _ _ _} h ok =>
  canonical (runCheckedShare (implementation Library.Mini.linked) h ok)

theorem linkSharedJoin : Installed := fun {_ _ _ _ _ _ _ _} h ok =>
  canonical (runSharedJoin (implementation Library.Mini.linked) h ok)

theorem linkAll : Installed := fun {_ _ _ _ _ _ _ _} h ok =>
  canonical (runAll (implementation Library.Mini.linked) h ok)

end IteratorJoin.Mix
