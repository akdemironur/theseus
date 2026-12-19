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

/-- An output parameter can precede the queue or follow its members.
It may share storage with the buffer, subject to the caller's separation
of the output cell from the borrowed subrange. -/
def Site.outside (s : Site) (a : Addr) := a.block < s.root ∨ s.root + 4 < a.block

def Site.ownsBlock (s : Site) (j : Nat) := s.root ≤ j ∧ j ≤ s.root + 4

end Theseus.Library.Queue
