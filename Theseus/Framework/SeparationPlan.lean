import Theseus.Framework.Separation

/-! A delayed extraction binds a proposed deletion sequence to a
    current tree and three independent reification obligations. -/
namespace Theseus.Framework.Separation
open Logic

structure Target where
  source : Tree
  requests : Tree
  frame : Tree
  deriving Repr

structure Links (ρ : Table) (t : Target) (P Q F : Assertion) : Prop where
  source : Link ρ t.source P
  request : Link ρ t.requests Q
  frame : Link ρ t.frame F

def valid (s : Script) (t : Target) := check s t.source t.requests t.frame

theorem atTarget {ρ : Table} {P Q F : Assertion} {t : Target} {s : Script}
    (links : Links ρ t P Q F) (ok : valid s t = true) : Take P Q F :=
  replay links.source links.request links.frame ok

/-- Supply an explicit proof for any opaque boundary. No tactic state
    is carried from the proposing pass to this term. -/
macro "cpp_take_checked " script:term:arg " against " t:term:arg " using " h:term:arg : tactic =>
  `(tactic| exact atTarget (s := $script) (t := $t) $h (by decide))

end Theseus.Framework.Separation
