import LifetimeEnd

noncomputable section
namespace Transfer.Lifetime
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method Library.OneField

/- Setting the field to null retires both dynamic allocations. The
call still consumed the receiver and input slots, the local pointer
and the proposed scalar. Only the accepted scalar survives. -/
def changeTo (m : Memory) (a : Item) (new : Option Int) : Item :=
  {a with model := new.map (fun x => (m.blocks.size+3,x))}

def putPtr (m : Memory) (a : Item) (new : Option Int) : Memory :=
  put (dropped m (point a)) (site a).field (elem a) (ptr (changeTo m a new))

def endAt (m : Memory) : Option Int → Memory
  | none => padded m 4
  | some x => Fresh.pushed (padded m 3) x

def install (m : Memory) (a : Item) (new : Option Int) := endAt (putPtr m a new) new

def cost : Option Int → Nat
  | none => 4
  | some _ => 4

structure Update (m : Memory) (a : Item) (out : Memory) (b : Item) (n : Nat) : Prop where
  scopes : out.scopes = m.scopes
  patch : Patch ledger.book [a] [b] m out n
  source : ∀ j ∈ shape.owned b, j ∈ shape.owned a ∨ m.blocks.size ≤ j

variable {m out : Memory} {a : Item} {n j : Nat} {new : Option Int}

theorem endAt_same (lt : j < m.blocks.size) : (endAt m new).blocks[j]? = m.blocks[j]? := by
  cases new with
  | none => exact Object.holes_at lt 4
  | some x =>
    have before : j < (padded m 3).blocks.size := by
      simp [padded,Object.holes_size]
      omega
    exact Eq.trans (by simp [endAt,Fresh.pushed,Dynamic.install,Array.getElem?_push,Nat.ne_of_lt before])
      (show (padded m 3).blocks[j]? = _ from Object.holes_at lt 3)

theorem endAt_added {b : Block} (lo : m.blocks.size ≤ j)
    (live : (endAt m new).blocks[j]? = some (some b)) :
    ∃ x, new = some x ∧ j = m.blocks.size + 3 := by
  have lt := (Array.getElem?_eq_some_iff.mp live).choose
  cases new with
  | none => cases live.symm.trans ((Changes.holes m 4 (fun _ => False)).retired _ lo lt)
  | some x =>
    refine ⟨x,rfl,?_⟩
    by_cases ne : j = m.blocks.size + 3
    · exact ne
    simp only [endAt,Fresh.pushed,Dynamic.install,padded,Array.size_push,Object.holes_size] at lt
    have earlier : j < (padded m 3).blocks.size := by rw [padded,Object.holes_size]; omega
    simp [endAt,Fresh.pushed,Dynamic.install,Array.getElem?_push,Nat.ne_of_lt earlier] at live
    cases live.symm.trans ((Changes.holes m 3 (fun _ => False)).retired _ lo earlier)

namespace Ready

theorem stale (h : Ready m a) : MemberSlot (dropped m (point a))
    (site a).loc (site a).field shape.name held.id ((site a).header .live) (elem a) 0
    (.ptr .int) (ptr a) :=
  h.access.transport (fun _ _ e => dropped_other _ (h.live.excludes h.lease e))
    (dropped_runtime h.runtime _)

theorem update (h : Ready m a) (new : Option Int) :
    Update m a (install m a new) (changeTo m a new) (cost new) := by
  let mid := putPtr m a new
  let after := install m a new
  let changed := changeTo m a new
  have size : mid.blocks.size = m.blocks.size := by simp [mid,putPtr,put,dropped_size]
  have scopes : after.scopes = m.scopes := by
    cases new <;> exact dropped_scopes _ _
  have runtime : after.constantFloor = none := by
    simpa [Memory.constantFloor,scopes] using h.runtime
  have old : ∀ j, j < m.blocks.size → after.blocks[j]? = mid.blocks[j]? := by
    intro j lt
    exact endAt_same (m := mid) (new := new) (size.symm ▸ lt)
  have prior : ∀ j, j < m.blocks.size → j ≠ a.root+1 →
      after.blocks[j]? = (dropped m (point a)).blocks[j]? := by
    intro j lt ne
    exact (old j lt).trans (Array.getElem?_setIfInBounds_ne ne.symm)
  have keep : ∀ j, j < m.blocks.size → j ∉ shape.owned a → after.blocks[j]? = m.blocks[j]? := by
    intro j lt absent
    exact (prior j lt (fun e => absent (inside.mpr (.inl (.inr e))))).trans
      (dropped_other _ (fun eq => absent (inside.mpr (.inr eq))))
  have zero : after.blocks[0]? = some none := by
    refine (keep 0 (Array.getElem?_eq_some_iff.mp h.zero).choose ?_).trans h.zero
    intro own
    obtain ⟨_,valid⟩ := h.present own
    cases valid.symm.trans h.zero
  have live : Ready after changed := by
    refine ⟨⟨h.live.root,h.live.before,?_,?_⟩,zero,?_⟩
    · exact (prior a.root (Nat.lt_trans h.live.before h.live.size) (by omega)).trans h.stale.direct.present
    · have cell := h.stale.cell.after (w := ptr changed) trivial
      exact cell.transport (old _ h.live.size) runtime
    · intro j x eq
      obtain ⟨y,hy,eq⟩ := Option.map_eq_some_iff.mp eq
      cases eq
      subst new
      have entry := Dynamic.installed (padded mid 3) (Fresh.scalar x)
      have count : (padded mid 3).blocks.size = m.blocks.size+3 := by
        simp [padded,Object.holes_size,size]
      rw [count] at entry
      exact ⟨Nat.succ_ne_zero _,entry⟩
  refine ⟨scopes,⟨?_,?_,fun j lt absent => keep _ lt (mt owned.mpr absent),?_,?_⟩,?_⟩
  · intro b mem
    obtain rfl := List.mem_singleton.mp mem
    exact live
  · change (endAt mid new).blocks.size = _
    cases new <;> simp [endAt,Fresh.pushed,Dynamic.install,padded,Object.holes_size,size,cost]
  · intro j oldKey
    rcases inside.mp (owned.mp oldKey) with shared|dead
    · exact .inl (owned.mpr (inside.mpr (.inl shared)))
    obtain ⟨_,grant,_⟩ := h.lease _ dead
    exact .inr ((prior _ (Array.getElem?_eq_some_iff.mp grant.present).choose
      (fun e => h.live.excludes h.lease (.inr e) dead)).trans (h.lease.expired dead))
  · intro j b ge entry
    obtain ⟨x,hx,hj⟩ := endAt_added (m := mid) (new := new) (size.symm ▸ ge) entry
    rw [size] at hj
    exact owned.mpr (inside.mpr (.inr (by simp [point,changeTo,hx,hj])))
  · intro j mem
    rcases inside.mp mem with shared|arrived
    · exact .inl (inside.mpr (.inl shared))
    obtain ⟨x,eq⟩ := node arrived
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp eq
    cases eq
    exact .inr (by omega)

end Ready

end Transfer.Lifetime
