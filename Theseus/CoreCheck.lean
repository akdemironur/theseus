import Theseus.CoreProfile
import Theseus.CoreRules
import Theseus.Owned

namespace Theseus.CoreLife
open Ledger

def permitted : Outcome → Bool
  | .normal _ => true
  | .terminated msg => msg == "exception escaped cleanup during unwinding"
  | .fault _ => false

def site : State → Bool
  | .live k _ m => Owned.forest m &&
      (!k.isEmpty || m.blocks.all (·.all fun b => !Owned.tracked b))
  | .final o => permitted o

def edit : State → State → Bool
  | .live _ _ m, .live _ _ n => Owned.frame m n
  | _, _ => true

def checks : Checks := ⟨site,edit⟩

/-- A proof-producing validator. The first pass takes a Program directly.
The second pass takes a derivation of the instruction verification
conditions, composable across open regions of that same program. -/
structure Accepted (p : Program) : Prop where
  grammar : screen p = true
  code : Closed checks p (start p)

theorem Accepted.fragment (a : Accepted p) : Fragment p := screen_sound a.grammar

theorem rejection (h : screen p = false) : ¬ Accepted p := by
  intro a
  exact Bool.noConfusion (a.grammar.symm.trans h)

end Theseus.CoreLife
