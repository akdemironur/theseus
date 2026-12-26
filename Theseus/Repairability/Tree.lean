import Theseus.Repairability.Call

namespace Theseus.Repairability

abbrev Table := List (Key × Act)

/-- Branch indices start at the test entrance or the previous resumption.
    The same key always denotes the same answer, even at different sites. -/
structure Leg where
  path : List Nat
  key : Key
  action : Act
  deriving Repr

structure Trace where
  idx : Nat
  legs : List Leg
  tail : List Nat
  deriving Repr

/-- Each branch must cover the whole action domain in declaration order.
    A leaf records a single failing execution for the choices made so far. -/
inductive ConflictTree where
  | branch (key : Key) (children : List ConflictTree)
  | leaf (trace : Trace)
  deriving Repr

end Theseus.Repairability
