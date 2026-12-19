import Theseus.Logic.Contracts

namespace Theseus.Logic

/-- Returning from bump_many retires its private copy of count.
The tombstone remains at the end of the heap. -/
def manyOut (m : Memory) (a : Addr) (b : Block) (z : Int) : Memory :=
  { m with blocks := (putInt m a b z).blocks.push none }

end Theseus.Logic
