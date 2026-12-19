import Theseus.Control

/-! Optional storage observations for fixed executions. A transition to
a final state has no successor store. Record the last live inventory there,
without inferring a release from the erasure of memory. -/
namespace Theseus.AllocationTrace

structure Token where
  block : Nat
  array : Bool
  extent : Nat
  deriving DecidableEq, Repr

inductive Event where
  | acquire (token : Token)
  | release (token : Token)
  | boundary (remaining : List Token)
  deriving DecidableEq, Repr

def token (m : Memory) (j : Nat) : Option Token := do
  let some b ← m.blocks[j]? | none
  let .dynamic array := b.storage | none
  return ⟨j,array,b.size⟩

def inventory (m : Memory) : List Token :=
  (List.range m.blocks.size).filterMap (token m)

def difference (old next : List Token) : List Event :=
  (old.filter (fun a => decide (a ∉ next))).map Event.release ++
  (next.filter (fun a => decide (a ∉ old))).map Event.acquire

def observe : State → State → List Event
  | .live _ _ m, .live _ _ out => difference (inventory m) (inventory out)
  | .live _ _ m, .final _ => [.boundary (inventory m)]
  | .final _, _ => []

def Token.render (a : Token) : String :=
  let kind := if a.array then "array" else "single"
  s!"{a.block} {kind} {a.extent}"

def Event.render : Event → String
  | .acquire a => s!"allocation acquire {a.render}"
  | .release a => s!"allocation release {a.render}"
  | .boundary xs => s!"allocation boundary {xs.length}"

end Theseus.AllocationTrace
