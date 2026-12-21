import Theseus.Framework.LifetimeComposition

/-! Cancellation of a reserved scalar beneath abandoned operands. The
    exception and caller stack are unchanged. The storage remains owned. -/
noncomputable section
namespace Theseus.Tests.Renew.Cancel
open Logic Logic.Indexed Framework.LifetimeComposition Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {γ : GName} {m out : Memory} {id : String} {a : Addr} {b : Block}
  {i : Info} {ex : ExceptionObject} {k code : Code} {vs : Stack}

/-- The old slot has no live scalar during reservation. Integer points
    for other blocks, including any saved copy, are preserved. -/
theorem transport (abort : m.cancelPlacement id a = .ok out) :
    world γ m ∗ emp ⊢ |==> (world γ out ∗ emp) := by
  obtain ⟨before,_,old,dead,fr,phase,_⟩ := Memory.cancelPlacement_spec abort
  have keep : world γ m ⊢ world γ out := by
    apply world.transport
    intro j c n h
    have ne : j ≠ a.block := by
      intro eq
      have present : m.blocks[j]? = some (some c) := h.present
      rw [eq,old.block] at present
      cases Option.some.inj (Option.some.inj present)
      cases h.live.symm.trans phase
    exact h.transport (fr.other _ ne) (by simpa [Memory.inConstant] using dead.runtime)
  iintro ⟨W,-⟩
  imodintro
  ihave W := keep $$ W
  iframe

theorem endReserved (slot : Memory.IntSlot m id a b)
    (abort : m.cancelPlacement id a = .ok out) :
    heap γ m ∗ cell γ a b.generation .int .reserved .uninit ⊢ |==>
      (heap γ out ∗ cell γ a b.generation .int .ended .uninit) := by
  obtain ⟨_,c,old,dead,fr,_,phase,gen,empty,fill⟩ := Memory.cancelPlacement_spec abort
  cases Option.some.inj (Option.some.inj (slot.block.symm.trans old.block))
  apply inventory.update (preserve_slot slot dead fr)
  exact Valid.element (b := c) (a := a) ⟨dead.nonnull,dead.block,
    by rw [dead.start,dead.size]; decide,dead.type,gen,
    by simp [Memory.cellPhase,dead.scalar,phase],by simp [empty,fill],rfl,
    by simpa [Memory.inConstant] using dead.runtime⟩

/-- Change the scan prefix only if the machine selects precisely the
    same cancellation and suffix. Reuse the segment after its first step. -/
theorem scan {t : State}
    (found : nextUnwind ex code = .cleanup [.abortPlacement i id a] k)
    (diff : State.live (.propagate ex :: .commitPlacement i id a :: k) vs m ≠ t)
    (base : To p (.live (.propagate ex :: .commitPlacement i id a :: k) vs m) t) :
    To p (.live (.propagate ex :: code) vs m) t := by
  refine To.step (u := .live (.abortPlacement i id a :: .propagate ex :: k) vs m) ?_ rfl ?_
  · change [(dispatch p (.propagate ex) code vs m).2] = _
    simp [dispatch,found]
  unfold To at base
  generalize eq : ([] : Word) = w at base
  cases base with
  | refl => exact (diff rfl).elim
  | next _ more =>
    obtain ⟨_,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
    exact more _ (.unwindCleanup (code := [.abortPlacement i id a]) (rest := k) rfl)

theorem cut (abort : m.cancelPlacement id a = .ok out)
    (found : nextUnwind ex code = .cleanup [.abortPlacement i id a] k) :
    Fragment γ p (outside m a) ⟨code,vs,.raised ex,m⟩ ⟨k,vs,.raised ex,out⟩
      iprop(emp) iprop(emp) [] := by
  have h := cancel (p := p) (site := i) (ex := ex) (k := k) (vs := vs) abort
    (transport (γ := γ) abort)
  refine Fragment.lift (scan found ?_ h.1.path) h.1.keep (transport abort)
  intro same
  have length := congrArg (fun s => match s with
    | .live k _ _ => k.length
    | .final _ => 0) same
  simp [Port.state,resume] at length

theorem rule (slot : Memory.IntSlot m id a b)
    (abort : m.cancelPlacement id a = .ok out)
    (found : nextUnwind ex code = .cleanup [.abortPlacement i id a] k) :
    Rule γ p (.live (.propagate ex :: code) vs m) m
      (cell γ a b.generation .int .reserved .uninit) k vs
      (fun e actual w => iprop(⌜e = .raised ex ∧ actual = out ∧ w = []⌝ ∗
        cell γ a b.generation .int .ended .uninit)) := by
  have action := cut (p := p) (γ := γ) (vs := vs) abort found
  apply action.indexed
  dsimp only
  iintro H
  imod endReserved slot abort $$ H with ⟨W,C⟩
  imodintro
  iframe W C
  ipureintro
  exact ⟨rfl,rfl,rfl⟩

#print axioms transport
#print axioms endReserved
#print axioms scan
#print axioms cut
#print axioms rule
end Theseus.Tests.Renew.Cancel
