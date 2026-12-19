import Theseus.Memory

/-! Public method identities and the receiver's automatic storage site. -/
namespace Theseus.Library.IntList

def cls := "IntList"
def ty := Ty.record cls
def nodeCls := "IntListNode"
def nodeTy := Ty.record nodeCls
def nodeCtorName := "_ZN11IntListNodeC1EiPS_"
def ctorName := "_ZN7IntListC1Ev"
def pushName := "_ZN7IntList10push_frontEi"
def popName := "_ZN7IntList13try_pop_frontERi"
def emptyName := "_ZNK7IntList5emptyEv"
def reverseName := "_ZN7IntList7reverseEv"
def clearName := "_ZN7IntList5clearEv"
def dtorName := "_ZN7IntListD1Ev"

structure Site where
  id : String
  root : Nat

def Site.loc (s : Site) : Addr := ⟨s.root,0⟩

end Theseus.Library.IntList
