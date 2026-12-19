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

theorem newRoot : (creating m s xs x).node = newNode m x := by
  simp [creating,Build.node,newNode,Method.body,Method.Arg.cost]

theorem allocated (h : Ready m s xs) : Environment m (creating m s xs x).allocated s := by
  have env := (Environment.frame (arg := .val inputId x) h (show inputId ≠ "this" by decide)).enter
  have lt : m.blocks.size < (creating m s xs x).mem.blocks.size :=
    (Array.getElem?_eq_some_iff.mp env.self.present).choose
  exact ⟨fun j hj => (Build.prior (Nat.lt_trans hj lt)).trans (env.prior _ hj),env.receiver,
    env.self.transport (Build.prior lt) env.self.runtime⟩

theorem corresponding : (Pair.Allocation.mk parameters f.mem f.value f.tail).allocated = f.allocated := rfl

private theorem expanded : (creating m s xs x).allocated.blocks =
    let n := newNode m x
    Object.holes (((((m.blocks.push (some (Method.self cls s.loc))).push
      (some (Method.param .int (.num x)))).push (some n.header)).push
      (some (n.payload (.num x)))).push (some (n.link (.ptr (top xs))))) 3 := by
  unfold Build.allocated Build.blocks Build.payload Build.pointer
  rw [newRoot]
  rfl

private theorem release_slots {α : Type} (bs : Array (Option α)) (a b c d e v : α)
    (j : Nat) (lt : j < bs.size) :
    ((((((((((bs.push (some a)).push (some b)).push (some c)).push (some d)).push
      (some e)).push none).push none).push none).setIfInBounds j (some v)).setIfInBounds
      (bs.size+1) none).setIfInBounds bs.size none =
    ((((((((bs.push none).push none).push (some c)).push (some d)).push
      (some e)).push none).push none).push none).setIfInBounds j (some v) := by
  apply Array.ext_getElem?
  intro i
  by_cases one : bs.size = i
  · subst i
    simp (disch := omega) only [Array.getElem?_setIfInBounds,Array.size_setIfInBounds,
      Array.size_push,Array.getElem?_push,ite_eq_left,ite_eq_right]
  by_cases two : bs.size+1 = i
  · subst i
    simp (disch := omega) only [Array.getElem?_setIfInBounds,Array.size_setIfInBounds,
      Array.size_push,Array.getElem?_push,ite_eq_left,ite_eq_right]
  · simp only [Array.getElem?_setIfInBounds_ne one,Array.getElem?_setIfInBounds_ne two,
      Array.getElem?_setIfInBounds,Array.size_push,Array.getElem?_push,
      ite_eq_right (Ne.symm one),ite_eq_right (Ne.symm two)]

private theorem release_pair {mem : Memory}
    (scope : mem.scopes = {} :: Method.scope (Method.Arg.val inputId x) m.blocks.size :: m.scopes) :
    mem.leave.leave =
      Method.release (Method.release ⟨mem.blocks,m.scopes⟩ (m.blocks.size+1)) m.blocks.size := by
  cases mem with
  | mk blocks scopes =>
    change scopes = _ at scope
    subst scopes
    rfl

theorem releasedFrame (h : Ready m s xs) :
    (prepend (creating m s xs x).allocated s xs (newNode m x)).leave.leave = pushed m s xs x := by
  let current := prepend (creating m s xs x).allocated s xs (newNode m x)
  let raw := Memory.mk current.blocks m.scopes
  let last := {raw with blocks := raw.blocks.setIfInBounds (m.blocks.size+1) none}
  have bound : s.field.block < m.blocks.size := h.layout.bound
  have first : raw.blocks[m.blocks.size+1]? = some (some (Method.param .int (.num x))) := by
    simp only [raw,current,prepend,put,expanded,Array.getElem?_setIfInBounds_ne
      (by omega : s.field.block ≠ m.blocks.size+1),Object.holes,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have second : last.blocks[m.blocks.size]? = some (some (Method.self cls s.loc)) := by
    simp only [last,raw,current,prepend,put,expanded,Array.getElem?_setIfInBounds_ne
      (by omega : m.blocks.size+1 ≠ m.blocks.size),Array.getElem?_setIfInBounds_ne
      (by omega : s.field.block ≠ m.blocks.size),Object.holes,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  rw [release_pair (m := m) (x := x) rfl]
  rw [Method.release_param (m := ⟨current.blocks,m.scopes⟩) first]
  change Method.release last m.blocks.size = _
  rw [Method.release_param (t := .ptr ty) (v := .ptr s.loc) second]
  have eq : last.blocks.setIfInBounds m.blocks.size none = (pushed m s xs x).blocks := by
    simp only [last,raw,current,pushed,prepend,put,expanded,added.expanded,Object.holes]
    exact release_slots _ _ _ _ _ _ _ _ bound
  exact congrArg (fun bs => Memory.mk bs m.scopes) eq

end Theseus.Applications.Nodes
