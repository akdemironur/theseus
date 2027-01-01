import Imported
import Theseus.Behavior

namespace App
open Theseus

-- Null owns nothing. A non-null handle owns one live generation-zero
-- scalar int. release never reads the int, so new int is allowed too.
inductive Contents where
  | initialized (value : Int)
  | uninitialized

def Contents.stored : Contents → Value
  | .initialized x => .num x
  | .uninitialized => .uninit

abbrev Holding := Option (Nat × Contents)  -- allocation identity and contents

def oldPointer : Holding → Addr
  | none => .null
  | some (j, _) => ⟨j, 0⟩

def pointee : Holding → Memory → Prop
  | none, _ => True
  | some (j, x), m => ∃ b : Block,
    j ≠ 0 ∧ m.blocks[j]? = some (some b) ∧ b.storage = .dynamic false ∧
    b.ty = some .int ∧ b.size = 1 ∧ b.generation = 0 ∧ b.phase = .live ∧
    b.cells.getD 0 b.fill = x.stored ∧ b.scalarPrefix = none ∧ b.elements = none ∧
    b.fields = [] ∧ b.pending = none ∧ b.whole = none ∧ b.destructor = none ∧
    b.derivedRoot = none

-- Return the old pointer. The only caller write is ptr = nullptr.
-- The receiver parameter and saved pointer leave two retired slots.
def released (q : Holding) (ptr : Addr) (m : Memory) (result : Value) (out : Memory) : Prop :=
  result = .ptr (oldPointer q) ∧ pointee q out ∧
  ∃ cleared, m.write (.loc ptr) (.ptr .null) = .ok cleared ∧
    out = {cleared with blocks := (cleared.blocks.push none).push none}

-- Call setup. Resolve the member in the selected record and follow its
-- binding in this receiver. No field offset or block number is fixed.
def ptrKey : String := Id.run do
  let some r := program.records.find? (·.name == "UniqueInt") | return ""
  let some ptr := r.fields.find? (·.id == "field:UniqueInt/ptr") | return ""
  return ptr.id

def ptrField (p : Program) : Option Param := do
  let r ← p.records.find? (·.name == "UniqueInt")
  r.fields.find? (·.id == ptrKey)

def ready (a ptr : Addr) (q : Holding) (m : Memory) : Prop :=
  m.constantFloor = none ∧ m.blocks.size + 2 ≤ 2^31 ∧ pointee q m ∧
  ∃ (b c : Block) (f : Member),
    a.block ≠ 0 ∧ m.blocks[a.block]? = some (some b) ∧ a.index < b.size ∧
    b.ty = some (.record "UniqueInt") ∧ b.phase = .live ∧ b.elements = none ∧
    b.derivedRoot = none ∧ b.arraySite = none ∧
    b.fields.find? (·.id == ptrKey) = some f ∧ f.binding = some ptr ∧
    ptr.block ≠ 0 ∧ m.blocks[ptr.block]? = some (some c) ∧ ptr.index < c.size ∧
    c.ty = some (.ptr .int) ∧ Memory.cellPhase c ptr.index = .live ∧
    c.cells.getD ptr.index c.fill = .ptr (oldPointer q)

def Claim (p : Program) : Prop :=
  ptrField p = some ⟨ptrKey, .ptr .int, false⟩ ∧
  (∀ value : Option Contents, ∃ a ptr q m, q.map Prod.snd = value ∧ ready a ptr q m) ∧
  ∀ a ptr q m, ready a ptr q m →
    ∀ (i : Info) (k : Code) (order : List Nat) (args rest : Stack),
      gather order args = ([.ptr a], rest) → dispatchPhase m (.loc a) k = .loc a →
      ∃ result out, released q ptr m result out ∧
        Behavior.MustReach p (.live (.invoke i symbol order :: k) args m)
          (.live k (result :: rest) out) (fun x y => RollbackTrace.observe x y = [])

end App
