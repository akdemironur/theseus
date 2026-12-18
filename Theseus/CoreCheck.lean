import Theseus.CoreProfile
import Theseus.CoreRules
import Theseus.OwnedRoster
import Theseus.OwnedLayout

namespace Theseus.CoreLife
open Ledger

def permitted : Outcome → Bool
  | .normal _ => true
  | .terminated msg => msg == "exception escaped cleanup during unwinding"
  | .fault _ => false

/-- The pending register instruction marks the boundary between a
constructor and its caller, on both normal and exceptional paths. -/
def atRegister (m : Memory) (d : String) : Value → Bool
  | .loc a => !m.scopes.isEmpty && !d.isEmpty && a.index == 0 &&
    m.blocks[a.block]?.join.any fun x => Owned.record x && decide (x.phase = .constructing)
  | _ => false

def guardCode (m : Memory) : Code → Bool
  | .register d obj :: _ | .propagate _ :: .register d obj :: _ => atRegister m d obj
  | _ => true

def site (b : Ledger.Book) : State → Bool
  | .live k _ m => Owned.forest m && guardCode m k && Owned.rosters m b &&
      (!k.isEmpty || m.blocks.all (·.all fun b => !Owned.tracked b))
  | .final o => permitted o

def edit : State → State → Bool
  | .live _ _ m, .live _ _ n => Owned.frame m n && Owned.layout m n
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
