import Theseus.Framework.Normalize

/-!
A restricted staged evaluator. Atomic inputs have already been chosen in
the caller's context. The normal interpretation keeps only Nat measures.
A normalization equality must be used at the precise source expression.
There is no rule for substituting memory, arbitrary indexed reads or
values of live cells across effects.
-/
namespace Theseus.Framework.Normalize
open Logic Logic.Indexed Library

inductive Measure where
  | lit (n : Nat)
  | capacity (m : Memory) (used : Nat)
  | extend (x : Int) (tail : List Int)
  | change (xs : List Int) (i : Nat) (x : Int)
  | total (xs ys : List Int)
  | block (a : Addr) (i : Nat)
  | offset (a : Addr) (i : Nat)
  | add (a b : Measure)
  | mul (k : Nat) (v : Measure)

namespace Measure

def source : Measure → Nat
  | .lit n => n
  | .capacity m k => (Method.padded m k).blocks.size
  | .extend x xs => (x::xs).length
  | .change xs i x => (xs.set i x).length
  | .total xs ys => (xs ++ ys).length
  | .block a i => (advance a i).block
  | .offset a i => (advance a i).index
  | .add a b => a.source + b.source
  | .mul k a => k*a.source

def normal : Measure → Nat
  | .lit n => n
  | .capacity m k => m.blocks.size + k
  | .extend _ xs => xs.length + 1
  | .change xs _ _ => xs.length
  | .total xs ys => xs.length + ys.length
  | .block a _ => a.block
  | .offset a i => a.index + i
  | .add a b => a.normal + b.normal
  | .mul k a => k*a.normal

theorem sound (t : Measure) : t.source = t.normal := by
  induction t with
  | capacity m k => exact Method.padded_size
  | change xs i x => exact List.length_set
  | total xs ys => exact List.length_append
  | add _ _ il ir => simp only [source,normal,il,ir]
  | mul k _ ih => exact congrArg (k*·) ih
  | _ => rfl

theorem bound (t : Measure) (limit : Nat) : t.source ≤ limit ↔ t.normal ≤ limit :=
  t.sound ▸ Iff.rfl

theorem prior {m : Memory} {j : Nat} (before : j < m.blocks.size) (count : Nat) :
    (Method.padded m count).blocks[j]? = m.blocks[j]? :=
  Object.holes_at before count

def entry (m : Memory) (paid : Nat) (x : Int) (xs : List Int) : Measure :=
  .add (.capacity m paid) (.add (.mul 4 (.extend x xs)) (.lit 3))

def remaining (m : Memory) (paid : Nat) (xs : List Int) : Measure :=
  .add (.capacity m (paid+3+1)) (.add (.mul 4 (.lit xs.length)) (.lit 3))

end Measure
end Theseus.Framework.Normalize
