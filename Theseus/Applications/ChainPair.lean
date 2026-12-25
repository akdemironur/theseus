import Theseus.Applications.ChainClear
import Theseus.Framework.PairSelect
import Theseus.Library.IntList.PushResult
import Theseus.Logic.Assignment

namespace Theseus.Applications.Nodes
open Framework Library Library.IntList Logic Logic.Indexed

def pairCtor := cpp_select% (definition library nodeCtorName)
def pairRecord := cpp_select% (layout library nodeCls)
def parameters := cpp_select% (Pair.describe pairCtor)

theorem pairSelected {p : Program} (h : Header.Linked library p) : Pair.Selected p parameters := by
  apply Pair.Selected.ofLink _ (pairCtor.link h) (pairRecord.link h)
  · constructor <;> first | rfl | decide | intro; rfl
  all_goals rfl

def pushDecl := cpp_select% (definition library pushName)
abbrev inputId := (cpp_select% (Part.formal pushDecl.fn 1)).id

def creating (m : Memory) (s : Site) (xs : List Node) (x : Int) : Build :=
  ⟨Method.body cls s.loc (.val inputId x) m,x,top xs⟩


variable {m : Memory} {s : Site} {xs : List Node} {x : Int} {f : Build}

theorem newRoot : (creating m s xs x).node = newNode m x :=
  PushLayout.newRoot

theorem allocated (h : Ready m s xs) : Environment m (creating m s xs x).allocated s :=
  PushLayout.environment (by decide) h

theorem corresponding : (Pair.Allocation.mk parameters f.mem f.value f.tail).allocated = f.allocated := rfl

theorem releasedFrame (h : Ready m s xs) :
    (prepend (creating m s xs x).allocated s xs (newNode m x)).leave.leave = pushed m s xs x :=
  PushLayout.releasedFrame h.layout.bound

end Theseus.Applications.Nodes
