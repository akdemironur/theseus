-- Theseus count-where [[">=",0],["<=","key"]]
import Imported
import Theseus.Behavior

namespace App
open Theseus

def allowed (xs : List Int) (_ : Int) : Prop := xs.length ≤ 2147483647
def objective (xs : List Int) (key : Int) : Nat := xs.countP (fun x => decide (x ≥ (0 : Int) ∧ x ≤ key))

theorem nonempty : allowed [1] 2 := by unfold allowed; decide
theorem Audit.sample0 : allowed [-1] (1) ∧ objective [-1] (1) = 0 := by unfold allowed objective; decide
theorem Audit.sample1 : allowed [0] (0) ∧ objective [0] (0) = 1 := by unfold allowed objective; decide
theorem Audit.sample2 : allowed [0] (-1) ∧ objective [0] (-1) = 0 := by unfold allowed objective; decide
theorem Audit.sample3 : allowed [1] (1) ∧ objective [1] (1) = 1 := by unfold allowed objective; decide
theorem Audit.sample4 : allowed [0] (1) ∧ objective [0] (1) = 1 := by unfold allowed objective; decide

def privateSlots : Nat := 5

def arguments (a : Addr) (xs : List Int) (key : Int) : Stack := [.ptr a, .num xs.length, .num key]

-- An empty slice needs no live cells and may start at null.
def liveInput (m : Memory) (a : Addr) (xs : List Int) : Prop :=
  ∀ (j : Nat) (x : Int), xs[j]? = some x →
    ∃ b : Block, a.block ≠ 0 ∧ m.blocks[a.block]? = some (some b) ∧
      a.index + j < b.size ∧ b.ty = some .int ∧
      Memory.cellPhase b (a.index + j) = .live ∧
      b.cells.getD (a.index + j) b.fill = .num x ∧ b.elements = none

def preservesCaller (m out : Memory) : Prop :=
  out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size + privateSlots ∧
  (∀ j, j < m.blocks.size → m.blocks[j]? = out.blocks[j]?) ∧
  (∀ j, m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none)

def callReady (m : Memory) (a : Addr) (xs : List Int) (key : Int)
    (order : List Nat) (stack vs : Stack) : Prop :=
  m.constantFloor = none ∧ a.block < m.blocks.size ∧ liveInput m a xs ∧
  m.blocks.size + privateSlots ≤ 2^31 ∧ gather order stack = (arguments a xs key, vs)

def Claim (p : Program) : Prop :=
  (∃ xs key, allowed xs key) ∧
  (∀ xs key, allowed xs key → ∃ m a stack, callReady m a xs key [0, 1, 2] stack []) ∧
  ∀ (m : Memory) (a : Addr) (xs : List Int) (key : Int)
      (i : Info) (k : Code) (vs : Stack) (order : List Nat) (stack : Stack),
      allowed xs key → callReady m a xs key order stack vs →
      let answer : Int := objective xs key
      (-2147483648 : Int) ≤ answer ∧ answer ≤ 2147483647 ∧
      ∃ out : Memory, preservesCaller m out ∧
        Behavior.MustReach p (.live (.invoke i symbol order :: k) stack m)
          (.live k (.num answer :: vs) out) (fun x y => RollbackTrace.observe x y = [])

end App
