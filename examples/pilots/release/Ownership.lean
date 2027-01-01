import Spec
import Theseus.Framework.FieldSteps
import Theseus.Library.Unique.Asset
import Theseus.Logic.SegmentSound

noncomputable section
namespace App
open Theseus Logic Logic.Indexed Library Iris Iris.BI
local bi (IProp CppGF)

def handle (γ : GName) (ptr : Addr) (g : Nat) (q : Holding) :=
  cell γ ptr g (.ptr .int) .live (.ptr (oldPointer q))

-- The initialized case reduces to Unique.asset. The uninitialized
-- case transfers the same ticket with a writable, unreadable cell.
def asset (γ : GName) : Holding → Assertion
  | none => iprop(emp)
  | some (j,x) => iprop(owner γ j (.dynamic false) .int 1 ∗ cell γ ⟨j,0⟩ 0 .int .live x.stored)

def owns (γ : GName) (ptr : Addr) (g : Nat) (q : Holding) :=
  iprop(handle γ ptr g q ∗ asset γ q)

-- A fresh logical world for this model of a caller. This step is never
-- a rule for minting a second asset in an existing client's world.
private theorem beginBatch {m : Memory} (xs : Batch)
    (unique : (xs.map Prod.fst).Nodup)
    (valid : ∀ k e, (k, e) ∈ xs → Valid m k e) :
    ⊢ |==> ∃ γ, heap γ m ∗ tickets γ xs := by
  let noKeys : Facts := fun _ _ => False
  imod inventory.allocate noKeys with ⟨%γ,H⟩
  imod Batch.issue (P := noKeys) unique valid
    (fun _ _ h => h.elim) (fun _ _ h => h.elim) $$ H with ⟨H,X⟩
  imodintro
  iexists γ
  unfold heap
  iframe

variable {m out : Memory} {ptr : Addr} {c : Block} {q : Holding} {g : Nat}
  {j : Nat} {x : Contents}

private theorem apart (h : pointee (some (j, x)) m)
    (s : Slot m ptr c g (.ptr .int) .live (.ptr (oldPointer (some (j, x))))) :
    ptr.block ≠ j := by
  obtain ⟨b, _, hb, _, ty, _⟩ := h
  intro eq
  rw [← eq, s.present] at hb
  cases Option.some.inj (Option.some.inj hb)
  rw [s.ty] at ty
  contradiction

private theorem establish (h : pointee q m)
    (s : Slot m ptr c g (.ptr .int) .live (.ptr (oldPointer q))) :
    ⊢ |==> ∃ γ, heap γ m ∗ owns γ ptr g q := by
  cases q with
  | none =>
    apply beginBatch (m := m) [(cellKey ptr, .cell g (.ptr .int) .live (.ptr .null))] (by simp)
    intro k e mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact .element s
  | some data =>
    obtain ⟨j, x⟩ := data
    have diff := apart h s
    obtain ⟨b, nz, present, kind, ty, size, gen, phase, value, scalar, _⟩ := h
    have alloc : Allocation m j b (.dynamic false) .int 1 := ⟨nz, present, kind, ty, size⟩
    have access : Slot m ⟨j, 0⟩ b 0 .int .live x.stored :=
      ⟨nz, present, by simp [size], ty, gen, by simp [Memory.cellPhase, scalar, phase],
       value, by cases x <;> first | rfl | trivial, s.runtime⟩
    let keys : Batch := [(cellKey ptr, .cell g (.ptr .int) .live (.ptr ⟨j, 0⟩)),
      (ownerKey j, .owner (.dynamic false) .int 1), (cellKey ⟨j, 0⟩, .cell 0 .int .live x.stored)]
    have unique : (keys.map Prod.fst).Nodup := by simp [keys, ownerKey, cellKey, diff]
    have valid : ∀ k e, (k, e) ∈ keys → Valid m k e := by
      intro k e mem
      simp only [keys, List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .element s
      · exact .allocation alloc
      · exact .element access
    simp only [owns, handle, asset, oldPointer, owner, cell]
    imod beginBatch keys unique valid with ⟨%γ,H,X⟩
    imodintro
    iexists γ
    simp only [keys, tickets]
    icases X with ⟨A,O,V,-⟩
    iframe

-- Both the physical execution and the transfer refer to this exact
-- result and output store. F may include arbitrary other handles.
structure Realizes (p : Program) (s : State) (m : Memory) (ptr : Addr)
    (g : Nat) (q : Holding) (k : Code) (rest : Stack) (v : Value) (out : Memory) : Prop where
  init : ⊢ |==> ∃ γ, heap γ m ∗ owns γ ptr g q
  path : To p s (.live k (v :: rest) out)
  transfer : ∀ γ F, iprop(heap γ m ∗ owns γ ptr g q ∗ F ⊢
    |==> (heap γ out ∗ ⌜released q ptr m v out⌝ ∗
       handle γ ptr g none ∗ asset γ q ∗ F))

theorem Realizes.sound {p : Program} {s : State} {k : Code} {rest : Stack} {v : Value}
    (h : Realizes p s m ptr g q k rest v out) :
    released q ptr m v out ∧ Behavior.MustReach p s (.live k (v :: rest) out)
      (fun x y => RollbackTrace.observe x y = []) := by
  refine ⟨?_, h.path.sound⟩
  apply pure_soundness (PROP := Assertion)
  refine (show iprop(⊢ |==> ⌜released q ptr m v out⌝) from ?_).trans bupd_elim
  imod h.init with ⟨%γ,H,X⟩
  imod h.transfer γ iprop(emp) $$ [$H $X] with ⟨-,%post,-⟩
  imodintro
  ipureintro
  exact post

def after (m : Memory) (ptr : Addr) (c : Block) :=
  Method.padded (put m ptr c (.ptr .null)) 2

theorem realize {p : Program} {s : State} {k : Code} {rest : Stack}
    (h : pointee q m) (slot : Slot m ptr c g (.ptr .int) .live (.ptr (oldPointer q)))
    (path : To p s (.live k (.ptr (oldPointer q) :: rest) (after m ptr c))) :
    Realizes p s m ptr g q k rest (.ptr (oldPointer q)) (after m ptr c) := by
  refine ⟨establish h slot, path, ?_⟩
  have live : pointee q (after m ptr c) := by
    cases q with
    | none => trivial
    | some data =>
      obtain ⟨j,x⟩ := data
      have diff := apart h slot
      obtain ⟨b, nz, hb, props⟩ := h
      have lt := (Array.getElem?_eq_some_iff.mp hb).choose
      refine ⟨b, nz, (Object.holes_at ?_ 2).trans ?_, props⟩
      · simpa [put] using lt
      · simp [put, diff, hb]
  intro γ F
  have pad : heap γ (put m ptr c (.ptr .null)) ⊢ heap γ (after m ptr c) := by
    apply heap.transport (out := after m ptr c) _ slot.runtime
    intro j b present
    exact (Object.holes_at (Array.getElem?_eq_some_iff.mp present).choose 2).trans present
  simp only [owns, handle, show oldPointer none = .null from rfl]
  iintro ⟨H,⟨P,A⟩,F⟩
  imod Indexed.write (w := .ptr .null) slot trivial $$ [$H $P] with ⟨H,P⟩
  ihave H := pad $$ H
  imodintro
  iframe
  ipureintro
  exact ⟨rfl, live, _, slot.write _, rfl⟩

-- A caller can spend the transferred asset once. Neither the address nor
-- even the full cell loan authorizes deleting the allocation.
theorem cannotFreeBorrow (h : pointee (some (j, x)) m)
    (slot : Slot m ptr c g (.ptr .int) .live (.ptr (oldPointer (some (j,x))))) :
    ¬ ∀ γ, iprop(heap γ m ∗ cell γ ⟨j,0⟩ 0 .int .live x.stored ⊢ |==> heap γ (Dynamic.released m j)) := by
  have grant := establish h slot
  obtain ⟨_, _, hb, _⟩ := h
  intro free
  apply pure_soundness (PROP := Assertion)
  refine (show iprop(⊢ |==> ⌜False⌝) from ?_).trans bupd_elim
  simp only [owns, asset] at grant
  imod grant with ⟨%γ,H,-,O,X⟩
  imod free γ $$ [$H $X] with H
  imodintro
  ihave %bad := stale_owner (kind := .dynamic false) (t := .int) (n := 1)
    (Dynamic.released_at hb) $$ [$H $O]
  contradiction

theorem cannotDuplicate (γ : GName) (y : Contents) :
    asset γ (some (j, x)) ∗ asset γ (some (j, y)) ⊢ False :=
  by
    simp only [asset]
    iintro ⟨⟨O,-⟩,T,-⟩
    iapply owner_exclusive $$ [$O $T]

theorem cannotReuse (γ : GName) (h : pointee (some (j, x)) m) :
    heap γ (Dynamic.released m j) ∗ asset γ (some (j, x)) ⊢ False := by
  obtain ⟨_, _, present, _⟩ := h
  simp only [asset]
  iintro ⟨H,O,-⟩
  iapply stale_owner (Dynamic.released_at present) $$ [$H $O]

end App
