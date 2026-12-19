import Theseus.Framework.ReceiverField
import Theseus.Framework.MethodBlock
import Theseus.Library.IntList.Effects

/-! Pure layout to receiver projections. The expression sites, member
    access, operand schedules and local names come from the selected
    method. No assumptions about the caller's other objects. -/
namespace Theseus.Applications.Nodes
open Framework Library Library.IntList Logic Logic.Indexed
variable {m out : Memory} {s : Site} {a : Addr} {phase : Phase}
  {xs : List Node} {n : Node} {id : String} {count : Nat}

def member (s : Site) := ((s.header .live).fields.head?.map (·.id)).getD ""

theorem receiver (inside : Inside m s a phase) : ReceiverField m s.loc s.field (member s) :=
  ⟨inside.receiver,inside.active.designate,inside.active.member⟩

theorem callable (h : Ready m s xs phase) (ok : phase = .live ∨ phase = .destroying) :
    Callable m cls s.loc := by
  have act := h.layout.active ok
  exact ⟨h.runtime,act.mostDerived,act.checkCall,act.recordName⟩

theorem base (h : Chain m xs) : top xs = ⟨(top xs).block,0⟩ ∧
    ((top xs).block == 0) = xs.isEmpty ∧ ((top xs).block != 0) = !xs.isEmpty := by
  cases h with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | @cons n _ nd _ => exact ⟨rfl,beq_eq_false_iff_ne.mpr nd.nz,bne_iff_ne.mpr nd.nz⟩

def shell (m : Memory) (s : Site) (count : Nat) :=
  (Method.padded (Method.frame cls s.loc .none m) count).enter

theorem exposed (h : Ready m s xs phase) (count : Nat) :
    Environment m (shell m s count) s :=
  ((Environment.frame (arg := .none) h trivial).pad count).enter

theorem nz (e : Environment m out s) : out.blocks.size ≠ 0 :=
  Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (Array.getElem?_eq_some_iff.mp e.self.present).choose)

theorem saved (h : Ready m s (n::xs) phase) (ok : phase = .live ∨ phase = .destroying)
    (ne : id ≠ "this") :
    let cur := savedPtr (shell m s count) id nodeTy n.loc
    Inside cur s n.loc phase ∧ NodeAt cur n (top xs) := by
  have inner := (exposed h count).place ne (PointerLocal.filled id nodeTy n.loc)
  exact ⟨inner.inside h ok,(inner.ready h).first⟩

theorem moved (h : Ready m s (n::xs) phase) :
    put (savedPtr (shell m s count) id nodeTy n.loc)
      s.field (s.member (.ptr n.loc)) (.ptr (top xs)) =
    savedPtr (shell (IntList.advance m s n xs) s count) id nodeTy n.loc := by
  unfold savedPtr
  rw [PointerLocal.commute _ _ _ ((exposed h count).slot h.headSlot)]
  unfold shell IntList.advance
  rw [put_enter,put_pad ((Environment.frame (arg := .none) h trivial).slot h.headSlot),put_frame h.headSlot]

theorem reach (h : Ready m s (n::xs) phase) (count : Nat) (id : String) :
    NodeAt (savedPtr (shell (IntList.advance m s n xs) s count) id nodeTy n.loc) n (top xs) := by
  have inner := exposed h.advance count
  have bound := h.held.layout.bound
  have node := h.held.transport (fun j own => inner.prior j (Nat.lt_of_le_of_lt own.2 bound))
    inner.self.runtime
  exact node.transport (fun _ own => PointerLocal.prior _ _
    (Nat.lt_of_le_of_lt own.2 node.layout.bound)) (PointerLocal.runtime _ _ node.data.runtime)

theorem freed (h : Ready m s (n::xs) phase) :
    erase (savedPtr (shell (IntList.advance m s n xs) s count) id nodeTy n.loc) n =
    savedPtr (shell (detach m s n xs) s count) id nodeTy n.loc := by
  have bound := h.held.layout.bound
  have lt : n.root+2 < (Method.frame cls s.loc .none (IntList.advance m s n xs)).blocks.size := by
    rw [frame_size]
    omega
  unfold savedPtr shell detach
  rw [erase_place (by simp only [enter_size,padded_size]; omega), erase_enter,
    erase_pad lt,erase_frame bound rfl]

end Theseus.Applications.Nodes
