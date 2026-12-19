import Theseus.Library.Queue.ClientSyntax

namespace Theseus.Library.Queue.ClientB
open Client

def source := file "examples/library/queue_b.cpp" false

def checks : List Test :=
  [⟨.push 10, true, 7, 31, 1⟩,
   ⟨.push 20, true, 8, 31, 2⟩,
   ⟨.pop none, true, 9, 31, 3⟩,
   ⟨.push 30, true, 10, 31, 4⟩,
   ⟨.pop none, true, 11, 31, 5⟩]

end Theseus.Library.Queue.ClientB
