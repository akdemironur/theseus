import Theseus.Memory

/-! Public names for calls and the automatic object site. Clients only
need the address of the object and the start of the borrowed range. -/
namespace Theseus.Library.Queue

def cls := "IntQueue"
def ty := Ty.record cls
def ctorName := "_ZN8IntQueueC1EPii"
def pushName := "_ZN8IntQueue8try_pushEi"
def popName := "_ZN8IntQueue7try_popERi"
def sizeName := "_ZNK8IntQueue4sizeEv"

structure Site where
  id : String
  root : Nat
  base : Addr

def Site.loc (s : Site) : Addr := ⟨s.root,0⟩

end Theseus.Library.Queue
