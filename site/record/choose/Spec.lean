import Imported
import Theseus.Behavior

namespace App
open Theseus

def allowed (x : Int) : Prop :=
  -2147483648 ≤ x ∧ x ≤ 2147483644

-- Only the expired parameter slot is new.
def effects (x : Int) (m : Memory) (ret : Value) (out : Memory) : Prop :=
  ret = .num (x + 3) ∧ out = { m with blocks := m.blocks.push none }

-- A runtime caller with room for one parameter.
def ready (m : Memory) : Prop :=
  m.constantFloor = none ∧ 0 < m.blocks.size ∧ m.blocks.size + 1 ≤ 2^31

def Claim (p : Program) : Prop :=
  allowed 2147483644 ∧ (∃ m, ready m) ∧
  ∀ x, allowed x → ∀ m, ready m → ∀ (i : Info) (k : Code) (vs : Stack),
    ∃ ret out, effects x m ret out ∧
      Behavior.MustReach p (.live (.invoke i symbol [0] :: k) (.num x :: vs) m)
        (.live k (ret :: vs) out) (fun a b => RollbackTrace.observe a b = [])

end App
