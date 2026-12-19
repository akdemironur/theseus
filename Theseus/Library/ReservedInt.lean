import Theseus.Library.Queue.ClientArray
import Theseus.Logic.Batch
import Theseus.Logic.Changes

/-! A complete automatic int can have a nontrivial initializer.
Issue its storage and reserved cell before the expression so that both
are in the frame during each open call. Use init_slot to publish the
live value once the initializer has returned. -/
noncomputable section
namespace Theseus.Logic.Indexed.Automatic.Site
open Iris Iris.BI
local bi (IProp CppGF)

def waiting (s : Site) := s.install s.reservedInt

def reservation (s : Site) (γ : GName) := iprop(
  owner γ s.blocks.size .auto .int 1 ∗ cell γ s.addr 0 .int .reserved .uninit)

variable {s : Site} {γ : GName}

theorem reserveInt (room : s.blocks.size < 2^31) :
    s.before.reserveLocal ⟨s.id,.int,false⟩ = .ok (s.waiting,s.addr) := by
  have small : ¬2147483648 ≤ s.blocks.size := Nat.not_le_of_lt room
  simp [Memory.reserveLocal,Memory.reserve,before,small]
  rfl

theorem installed_prior (s : Site) (b : Block) (j : Nat) (lt : j < s.blocks.size) :
    (s.install b).blocks[j]? = s.blocks[j]? := by
  simp only [install,Array.getElem?_push,ite_eq_right (Nat.ne_of_lt lt)]

theorem issueReservation (nz : s.blocks.size ≠ 0) (rt : s.waiting.constantFloor = none) :
    heap γ s.before ⊢ |==> (heap γ s.waiting ∗ s.reservation γ) := by
  let batch : Batch := [(ownerKey s.blocks.size,.owner .auto .int 1),
    (cellKey s.addr,.cell 0 .int .reserved .uninit)]
  have unique : (batch.map Prod.fst).Nodup := by simp [batch,ownerKey,cellKey,addr]
  have valid : ∀ k e, (k,e) ∈ batch → Valid s.waiting k e := by
    intro k e mem
    simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with eq|eq <;> cases eq
    · exact .allocation (j := s.blocks.size) (b := s.reservedInt)
        ⟨nz,s.present _,rfl,rfl,rfl⟩
    · exact .element (a := s.addr) (b := s.reservedInt)
        ⟨nz,s.present _,Nat.zero_lt_one,rfl,rfl,rfl,rfl,rfl,rt⟩
  have fresh : ∀ k e, Valid s.before k e → k ∉ batch.map Prod.fst := by
    intro k e h
    obtain ⟨b,hb⟩ := h.present
    have lt : k.1 < s.blocks.size := (Array.getElem?_eq_some_iff.mp hb).choose
    simp only [batch,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl) <;> exact (Nat.lt_irrefl _ lt)
  have preserve : ∀ k e, Valid s.before k e → Valid s.waiting k e := by
    intro k e h
    obtain ⟨b,hb⟩ := h.present
    exact h.transport (s.installed_prior _ _ (Array.getElem?_eq_some_iff.mp hb).choose) rt
  have add := Batch.issue (γ := γ) unique valid fresh preserve
  unfold heap reservation owner cell
  simp only [batch,tickets] at add
  iintro H
  imod add $$ H with ⟨H,O,C,-⟩
  imodintro
  iframe

theorem initReserved {m : Memory} {d : Nat} {W : Nat → Prop} (x : Int)
    (nz : s.blocks.size ≠ 0) (rt : s.waiting.constantFloor = none)
    (step : Changes s.waiting m d W) :
    ∃ out, m.initScalar s.addr (.num x) = .ok out ∧ Memory.SlotFrame m out s.addr ∧
      (∃ cells, out.blocks[s.blocks.size]? = some (some {s.liveInt x with cells})) ∧
      (heap γ m ∗ s.reservation γ ⊢ |==>
        (heap γ out ∗ owner γ s.blocks.size .auto .int 1 ∗ integer γ s.addr 0 x)) := by
  obtain ⟨cells,present⟩ := step.shape _ _ (s.present s.reservedInt)
  let b := {s.reservedInt with cells}
  have look : m.lookup s.id = .ok (.loc s.addr) := by
    simp [Memory.lookup,step.scopes,waiting,install,Pure.pure,Except.pure]
  have slot : Memory.IntSlot m s.id s.addr b :=
    ⟨by simp [Memory.inConstant,step.runtime rt],look,nz,rfl,present,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨out,init,issue⟩ := init_slot (γ := γ) (v := .num x) slot rfl trivial
  obtain ⟨_,_,scopes,sz,_,_,_,other⟩ := Memory.initScalar_effect init
  obtain ⟨alt,init',stored⟩ := Memory.initScalar_ready slot.block nz rfl slot.size
    slot.scalar rfl (.num x)
  rw [init] at init'
  cases init'
  refine ⟨out,init,⟨scopes,sz,other⟩,⟨_,stored⟩,?_⟩
  unfold reservation
  change heap γ m ∗ cell γ s.addr 0 .int .reserved .uninit ⊢
    |==> (heap γ out ∗ integer γ s.addr 0 x) at issue
  iintro ⟨H,O,C⟩
  imod issue $$ [$H $C] with ⟨H,C⟩
  imodintro
  iframe

end Theseus.Logic.Indexed.Automatic.Site
