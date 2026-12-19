import Theseus.Library.IntList.NodeTransfer

/-! The pushing method's parameters precede the new node. Expiring
them must preserve the new object, its fields and the receiver update. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed

abbrev pushArg (x : Int) := Method.Arg.val "d5" x
def newNode (m : Memory) (x : Int) : Node := ⟨m.blocks.size+2,x⟩
def build (m : Memory) (s : Site) (xs : List Node) (x : Int) : Build :=
  ⟨localMem s (pushArg x) m,x,top xs⟩
def added (m : Memory) (xs : List Node) (x : Int) : Memory :=
  (Build.mk (Method.padded m 2) x (top xs)).allocated
def prepend (m : Memory) (s : Site) (xs : List Node) (n : Node) :=
  put m s.field (s.member (.ptr (top xs))) (.ptr n.loc)
def pushed (m : Memory) (s : Site) (xs : List Node) (x : Int) :=
  prepend (added m xs x) s xs (newNode m x)

variable {m : Memory} {s : Site} {xs : List Node} {x : Int} {f : Build} {j : Nat}

theorem build.node : (build m s xs x).node = newNode m x := by
  simp [build,Build.node,newNode,localMem,Method.body,pushArg,Method.Arg.cost]

theorem Build.prior (lt : j < f.mem.blocks.size) : f.allocated.blocks[j]? = f.mem.blocks[j]? := by
  simp only [Build.allocated,Object.holes,Build.blocks,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

theorem build.env (h : Ready m s xs) :
    Environment m (build m s xs x).allocated s := by
  have env := (Environment.frame (arg := pushArg x) h (by change "d5" ≠ "this"; decide)).enter
  have lt : m.blocks.size < (build m s xs x).mem.blocks.size :=
    (Array.getElem?_eq_some_iff.mp env.self.present).choose
  exact ⟨fun j hj => (Build.prior (Nat.lt_trans hj lt)).trans (env.prior _ hj),env.receiver,
    env.self.transport (Build.prior lt) env.self.runtime⟩

private theorem expanded : (build m s xs x).allocated.blocks =
    let n := newNode m x
    Object.holes (((((m.blocks.push (some (Method.self cls s.loc))).push
      (some (Method.param .int (.num x)))).push (some n.header)).push
      (some (n.payload (.num x)))).push (some (n.link (.ptr (top xs))))) 3 := by
  unfold Build.allocated Build.blocks Build.payload Build.pointer
  rw [build.node]
  rfl

theorem added.expanded : (added m xs x).blocks =
    let n := newNode m x
    Object.holes ((((m.blocks.push none).push none).push
      (some n.header) |>.push (some (n.payload (.num x)))).push (some (n.link (.ptr (top xs))))) 3 := by
  have eq : (Build.mk (Method.padded m 2) x (top xs)).node = newNode m x := by
    simp [Build.node,newNode]
  unfold added Build.allocated Build.blocks Build.payload Build.pointer
  rw [eq]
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
    (scope : mem.scopes = {} :: Method.scope (pushArg x) m.blocks.size :: m.scopes) :
    mem.leave.leave =
      Method.release (Method.release ⟨mem.blocks,m.scopes⟩ (m.blocks.size+1)) m.blocks.size := by
  cases mem with
  | mk blocks scopes =>
    change scopes = _ at scope
    subst scopes
    rfl

theorem push_leave (h : Ready m s xs) :
    (prepend (build m s xs x).allocated s xs (newNode m x)).leave.leave = pushed m s xs x := by
  let current := prepend (build m s xs x).allocated s xs (newNode m x)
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

end Theseus.Library.IntList
