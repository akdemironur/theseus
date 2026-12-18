import Theseus.LifetimeChecker
import Theseus.LifetimeForest

namespace Theseus.Lifetime

def callTail (n : String) (a : Addr) (k : Code) : Code :=
  .endCall (ctor n) .void :: .drop :: .register (dtor n) (.loc a) :: k

def bodyCode (ns : List String) (fail : Bool) :=
  ns.map (fun n => Instr.exec (init n)) ++ [.exec (lastStmt fail)]

def claim (b : Block) (a : Addr) (s : Scope) :=
  if b.storage = .auto then s else {s with owned := a.block :: s.owned}

structure Site (m : Memory) (n : String) (a : Addr) (b : Block) (s : Scope)
    (ss : List Scope) (k : Code) : Prop where
  scopes : m.scopes = s :: ss
  owned : b.storage = .member ∨ (b.storage = .auto ∧ a.block ∈ s.owned)
  present : m.blocks[a.block]? = some (some b)
  index : a.index = 0
  size : b.size = 1
  phase : b.phase = .reserved
  ty : b.ty = some (.record n)
  gen : b.generation = 0
  empty : b.fields = []
  due : b.destructor = none
  plain : b.elements = none
  single : b.arraySite = none
  owed : b.owedAt = none
  chain : Chain m a.block
  fresh : replacementSite k = none
  site : constructionSite k = k
  arr : arrayDestination k = none
  base : baseDestination k = none
  pre : inheritedZero m k = .ok false
  dest : recordDestination m k = .ok (some a)

structure Active (m : Memory) (n : String) (a : Addr) (b : Block) (j : Nat)
    (outer : List Scope) : Prop where
  scopes : m.scopes = thisScope j :: outer
  ptr : m.blocks[j]? = some (some (thisBlock n a))
  present : m.blocks[a.block]? = some (some b)
  earlier : a.block < j
  index : a.index = 0
  size : b.size = 1
  phase : b.phase = .constructing
  plain : b.elements = none
  zero : b.zeroed = false
  chain : Chain m a.block

def opened (b : Block) (fs : List Member) (bytes : Nat) : Block :=
  {b with phase := .constructing, fields := fs, recordBytes := bytes, derivedRoot := none, zeroed := false}

end Theseus.Lifetime
