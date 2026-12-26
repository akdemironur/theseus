import Theseus.Repairability.Footprint
import Theseus.MemoryRules

open Theseus Theseus.Repairability

private def x : Block :=
  { storage := .dynamic true, ty := some .int, size := 3, fill := .num 5, cells := ∅ }
private def y : Block := {x with ty := some .uchar}
private def atCell (id i : Nat) := Value.ptr ⟨id,i⟩
private def sample (a b : Value) (first : Block := x) : Call :=
  ⟨"read", [a,b], [], [], {blocks := #[none, some first, some y]}⟩
private def near := sample (atCell 1 0) (atCell 1 1)
private def shifted := sample (atCell 1 1) (atCell 1 2)
private def apart := sample (atCell 1 0) (atCell 2 0)
private def aliasing := sample (atCell 1 0) (atCell 1 0)
private def readOnly : Footprint := {regions := [{arg := 0}, {arg := 1}]}
private def raw := {readOnly with raw := true}
private def rw : Footprint := {regions := [{arg := 0, count := 2, write := true},
    {arg := 1, write := true}]}

-- Equal bytes do not erase aliasing, signed offsets, generation or phase.
example : readOnly.observe near = readOnly.observe shifted := by decide +kernel
example : raw.observe near ≠ raw.observe shifted := by decide +kernel
example : readOnly.observe near ≠ readOnly.observe apart := by decide +kernel
example : readOnly.observe near ≠ readOnly.observe aliasing := by decide +kernel
example : readOnly.observe near ≠ readOnly.observe
    (sample (atCell 1 1) (atCell 1 0)) := by decide +kernel
example : readOnly.observe near ≠ readOnly.observe
    (sample (atCell 1 0) (atCell 1 1) {x with generation := 1}) := by decide +kernel
example : readOnly.observe near ≠ readOnly.observe
    (sample (atCell 1 0) (atCell 1 1) {x with phase := .constructing, scalarPrefix := some 2}) :=
  by decide +kernel

-- Inspection requires a live cell in every declared region, even through aliases.
private def ended := sample (atCell 1 0) (atCell 1 1) {x with phase := .ended}
private def building := sample (atCell 1 0) (atCell 1 1)
    {x with phase := .constructing, scalarPrefix := some 1}
example : readOnly.observe ended = none := by decide +kernel
example : readOnly.observe building = none := by decide +kernel
example : readOnly.observe (sample (atCell 1 0) (atCell 1 3)) = none := by decide +kernel
example : readOnly.observe (sample (.ptr .null) (atCell 1 1)) = none := by decide +kernel
example : readOnly.observe (sample (atCell 3 0) (atCell 1 1)) = none := by decide +kernel
example : readOnly.observe (sample (atCell 1 0) (atCell 1 1) {x with fill := .uninit}) = none :=
  by decide +kernel
example : readOnly.observe (sample (atCell 1 0) (atCell 1 1) {x with fill := .ptr .null}) = none :=
  by decide +kernel

-- Overlapping regions accept exactly one final value per distinct location.
example : rw.writable near = some [⟨1,0⟩,⟨1,1⟩] := by decide +kernel
example : rw.writable apart = some [⟨1,0⟩,⟨1,1⟩,⟨2,0⟩] := by decide +kernel
example : (rw.update near [1,2,3]).isNone := by decide +kernel
example : (rw.update near [1]).isNone := by decide +kernel
example : (rw.update apart [1,2,256]).isNone := by decide +kernel
example : (rw.update ended [1,2]).isNone := by decide +kernel
example : (rw.update building [1,2]).isNone := by decide +kernel
example : (readOnly.update near [17]).isNone := by decide +kernel
example : (readOnly.update near []).isSome := by decide +kernel
example : (rw.update {near with mem := near.mem.constantContext} [1,2]).isNone := by decide +kernel

-- Exercise the actual resumed caller, after restoring the declaration order.
private def launch := State.live [.invoke ⟨.int,.prvalue,"caller"⟩ "read" [1,0],.drop]
    [atCell 1 0, atCell 1 1,.num 23] near.mem
private def resumed : Option (List Int) := do
  let (key,resume) ← rw.lens ["read"] launch
  guard (rw.observe near == some key.2)
  let .live [.drop] [.num 8,.num 23] m ← resume (8,[11,22]) | none
  [⟨1,0⟩,⟨1,1⟩,⟨1,2⟩,⟨2,0⟩].mapM fun a => do
    let .num v ← (m.load (.loc a)).toOption | none
    return v
example : resumed = some [11,22,5,5] := by decide +kernel

namespace Theseus.Repairability.Footprint

private def Frame (m m' : Memory) (a : Addr) : Prop :=
  m'.blocks.size = m.blocks.size ∧ m'.scopes = m.scopes ∧ m'.load (.loc a) = m.load (.loc a)

private theorem write_other {m out : Memory} {a b : Addr} {value : Value}
    (h : m.write (.loc a) value = .ok out) (different : a ≠ b) : Frame m out b := by
  cases he : m.element a with
  | error => simp [Memory.write, he] at h
  | ok cell =>
    cases ha : Memory.accessFault cell a.index <;> simp [Memory.write, he, ha] at h
    subst out
    obtain ⟨nz, present, _⟩ := Memory.element_ok he
    obtain ⟨bound, get⟩ := Array.getElem?_eq_some_iff.mp present
    refine ⟨by simp, rfl, ?_⟩
    by_cases same : a.block = b.block
    · have other : a.index ≠ b.index := fun e => different (by cases a; cases b; grind)
      by_cases within : b.index < cell.size <;>
        simp [Memory.load, Memory.element, Memory.storageAt, ← same, nz, bound, get, within,
            Memory.accessFault, Memory.cellPhase, Std.TreeMap.getD_insert, other]
      rfl
    · simp only [Memory.load, Memory.element, Memory.storageAt,
        Array.getElem?_setIfInBounds_ne same]

private theorem stores_frame {m out : Memory} {a : Addr} {cells : List Addr} {values : List Int}
    (h : stores m cells values = some out) (outside : a ∉ cells) : Frame m out a := by
  induction cells generalizing values m with
  | nil => cases values <;> simp [stores] at h; subst out; exact ⟨rfl,rfl,rfl⟩
  | cons b bs ih =>
    cases values with
    | nil => simp [stores] at h
    | cons v vs =>
      rw [stores] at h
      simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨_,_,_,_,_,_,_,_,next,store,tail⟩ := h
      have stored : m.write (.loc b) (.num v) = .ok next := by
        cases e : m.write (.loc b) (.num v) <;> simp [e, Except.toOption] at store
        rw [store]
      have first := write_other (b := a) stored (fun eq => outside (by simp [eq]))
      have rest := ih tail (fun ha => outside (.tail _ ha))
      exact ⟨rest.1.trans first.1, rest.2.1.trans first.2.1, rest.2.2.trans first.2.2⟩

/-- A successful effect preserves the entire caller stack and every load
outside the declared write set, including cells in the same allocation. -/
theorem update_frame {fp : Footprint} {c : Call} {out : Memory} {a : Addr}
    {cells : List Addr} {values : List Int} (allowed : fp.writable c = some cells)
    (h : fp.update c values = some out) (outside : a ∉ cells) :
    out.blocks.size = c.mem.blocks.size ∧ out.scopes = c.mem.scopes ∧
      out.load (.loc a) = c.mem.load (.loc a) := by
  simp [update, allowed] at h
  exact stores_frame h outside

#print axioms update_frame

end Theseus.Repairability.Footprint
