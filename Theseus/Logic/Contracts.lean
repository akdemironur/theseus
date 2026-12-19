import Theseus.Logic.Segment

namespace Theseus.Logic

def Fits (n : Int) : Prop := -2147483648 ≤ n ∧ n ≤ 2147483647

structure HasInt (m : Memory) (a : Addr) (b : Block) (n : Int) : Prop where
  nz : a.block ≠ 0
  idx : a.index = 0
  present : m.blocks[a.block]? = some (some b)
  ty : b.ty = some .int
  size : b.size = 1
  live : b.phase = .live
  scalar : b.scalarPrefix = none
  cells : b.cells.getD 0 b.fill = .num n
  runtime : m.constantFloor = none

def putInt (m : Memory) (a : Addr) (b : Block) (n : Int) : Memory :=
  { m with blocks := m.blocks.setIfInBounds a.block (some {b with cells := b.cells.insert 0 (.num n)}) }

def Bump (p : Program) : Prop :=
  ∀ (i : Info) (k : Code) (vs : Stack) (m : Memory) (a : Addr) (b : Block) (n : Int),
    HasInt m a b n → Fits n → n < 2147483647 →
    To p (.live (.invoke i "_Z4bumpRi" [0] :: k) (.loc a :: vs) m)
      (.live k (.num (n+1) :: vs) (putInt m a b (n+1)))

end Theseus.Logic
