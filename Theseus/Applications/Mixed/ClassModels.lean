import Theseus.Framework.Automatic.PublicClass

/-! Client-visible models, source method keys and allocation charges.
The class implementations supply the interpretation of these footprints. -/
namespace Theseus.Applications.Mixed
open Framework.Automatic

namespace Chains

abbrev Model := List (Nat × Int)

def shape : Class.Shape Model where
  name := "IntList"
  ctor := "_ZN7IntListC1Ev"
  dtor := "_ZN7IntListD1Ev"
  initial _ := []
  reserve := 3
  members root nodes := (root + 1) :: nodes.flatMap (fun n => [n.1,n.1+1,n.1+2])
  cleanup nodes := 2 + nodes.length

def insert : Class.Unary Model where
  name := "_ZN7IntList10push_frontEi"
  allowed _ _ := true
  result _ _ := .unit
  update n nodes x := (n+2,x) :: nodes
  cost _ _ := 8

def vacant : Class.Observer Model where
  name := "_ZNK7IntList5emptyEv"
  allowed _ := true
  result nodes := boolean nodes.isEmpty
  cost _ := 1

end Chains

namespace Owner

abbrev Model := Nat × Option (Nat × Int)

def shape : Class.Shape Model where
  name := "UniqueInt"
  ctor := "_ZN9UniqueIntC1Ev"
  dtor := "_ZN9UniqueIntD1Ev"
  initial n := (n+1,none)
  reserve := 3
  members _ state := state.1 :: (state.2.map Prod.fst).toList
  cleanup _ := 1

def target : Class.Observer Model where
  name := "_ZNK9UniqueInt3getEv"
  allowed _ := true
  result state := match state.2.map Prod.fst with
    | none => .ptr .null
    | some j => .ptr ⟨j,0⟩
  cost _ := 1

end Owner
end Theseus.Applications.Mixed
