import Theseus.Library.IntList.Addition
import Theseus.Library.IntList.Contract

/-! Installing a single fresh node preserves the old chain. Exactly
three of the eight new slots survive method exit. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed

variable {m : Memory} {s : Site} {xs : List Node} {x : Int} {j : Nat}

theorem added.prior (lt : j < m.blocks.size) : (added m xs x).blocks[j]? = m.blocks[j]? := by
  rw [added.expanded]
  slot_lookup [Object.holes]

@[simp] theorem added.size : (added m xs x).blocks.size = m.blocks.size + 8 := by
  rw [added.expanded]
  simp [Object.holes_size,Nat.add_assoc]

theorem added.node (rt : m.constantFloor = none) :
    NodeAt (added m xs x) (newNode m x) (top xs) := by
  refine ⟨Nat.succ_ne_zero _,?_,
    ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩,
    ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩⟩
  all_goals
    rw [added.expanded]
    slot_lookup [Object.holes,Node.data,Node.next,newNode]

theorem added.retired (lo : m.blocks.size ≤ j) (hi : j < (added m xs x).blocks.size)
    (other : ¬(newNode m x).owns j) : (added m xs x).blocks[j]? = some none := by
  rw [added.size] at hi
  simp only [Node.owns,newNode] at other
  rw [added.expanded]
  slot_lookup [Object.holes]

theorem Ready.extended (h : Ready m s xs) : Ready (added m xs x) s xs :=
  h.transport (fun _ mem => added.prior (h.layout.owned mem)) h.runtime

theorem Ready.pushed (h : Ready m s xs) :
    Ready (IntList.pushed m s xs x) s (newNode m x :: xs) := by
  have ext := h.extended (x := x)
  have hold := added.node (xs := xs) (x := x) h.runtime
  have disjoint : ∀ j, (newNode m x).owns j → ¬footprint s xs j := by
    intro j own mem
    have := h.layout.owned mem
    simp only [newNode,Node.owns] at own
    omega
  refine ⟨h.nz,?_,ext.field.after (w := .ptr (newNode m x).loc) trivial,
    .cons (hold.transport ?_ h.runtime) (ext.chain.transport ?_ h.runtime),
    separated_cons.mpr ⟨fun j own old => disjoint j own (.inr old),h.sep⟩,?_⟩
  · have ne : s.field.block ≠ s.root := by simp [Site.field]
    simp [IntList.pushed,prepend,put,ne,ext.header]
  · intro j own
    have ne : s.field.block ≠ j := by rintro rfl; exact disjoint _ own (.inl s.ownsField)
    simp [IntList.pushed,prepend,put,ne]
  · intro j old
    have ne : s.field.block ≠ j := by rintro rfl; exact h.distinct _ s.ownsField old
    simp [IntList.pushed,prepend,put,ne]
  · intro j site mem
    exact (inside_cons.mp mem).elim (fun own => disjoint _ own (.inl site)) (h.distinct _ site)

theorem Ready.push_effect (h : Ready m s xs) : Effect m (IntList.pushed m s xs x) s xs (.push x) := by
  have changed : Changes (added m xs x) (IntList.pushed m s xs x) 0 (footprint s xs) :=
    Changes.write h.extended.field _ (.inl s.ownsField)
  refine ⟨rfl,by rw [changed.size,added.size]; rfl,?_,fun _ e => False.elim e,?_,?_,?_⟩
  · intro j lt away _
    exact (changed.same j (by rw [added.size]; omega) away).trans (added.prior lt)
  · intro j lo hi away
    apply changed.dead
    rw [changed.size] at hi
    exact added.retired lo hi (fun own => away (inside_cons.mpr (.inl own)))
  · intro j b live _
    exact changed.shape j b ((added.prior (Array.getElem?_eq_some_iff.mp live).choose).trans live)
  · intro j dead
    exact changed.dead j ((added.prior (Array.getElem?_eq_some_iff.mp dead).choose).trans dead)

/- The two method slots precede the same allocation for every
parameter name. Only the receiver field is written below those slots. -/
namespace PushLayout
def creating (inputId : String) (m : Memory) (s : Site) (xs : List Node) (x : Int) : Build :=
  ⟨Method.body cls s.loc (.val inputId x) m,x,top xs⟩

variable {inputId : String} {m : Memory} {s : Site} {xs : List Node} {x : Int} {f : Build}

theorem newRoot : (creating inputId m s xs x).node = newNode m x := by
  simp [creating,Build.node,newNode,Method.body,Method.Arg.cost]

theorem environment (distinct : inputId ≠ "this") (h : Ready m s xs) : Environment m (creating inputId m s xs x).allocated s := by
  have env := (Environment.frame (arg := .val inputId x) h distinct).enter
  have lt : m.blocks.size < (creating inputId m s xs x).mem.blocks.size :=
    (Array.getElem?_eq_some_iff.mp env.self.present).choose
  exact ⟨fun j hj => (Build.prior (Nat.lt_trans hj lt)).trans (env.prior _ hj),env.receiver,
    env.self.transport (Build.prior lt) env.self.runtime⟩

private theorem expanded : (creating inputId m s xs x).allocated.blocks =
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
  by_cases one : bs.size = i <;> by_cases two : bs.size+1 = i <;> try omega
  all_goals
    simp (disch := omega) only [Array.getElem?_setIfInBounds,Array.size_setIfInBounds,
      Array.size_push,Array.getElem?_push,ite_eq_left,ite_eq_right]

private theorem release_pair {mem : Memory}
    (scope : mem.scopes = {} :: Method.scope (Method.Arg.val inputId x) m.blocks.size :: m.scopes) :
    mem.leave.leave =
      Method.release (Method.release ⟨mem.blocks,m.scopes⟩ (m.blocks.size+1)) m.blocks.size := by
  simp only [Memory.leave,scope]
  rfl

theorem releasedFrame (bound : s.field.block < m.blocks.size) :
    (prepend (creating inputId m s xs x).allocated s xs (newNode m x)).leave.leave = pushed m s xs x := by
  let current := prepend (creating inputId m s xs x).allocated s xs (newNode m x)
  let raw := Memory.mk current.blocks m.scopes
  let last := {raw with blocks := raw.blocks.setIfInBounds (m.blocks.size+1) none}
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

end PushLayout

end Theseus.Library.IntList
