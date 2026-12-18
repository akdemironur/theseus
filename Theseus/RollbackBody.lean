import Theseus.AdoptionTrace
import Theseus.TreeInvariants
import Theseus.LocalEdit
import Theseus.UnwindBoundary

/-! Effects allowed while one leaf destructor runs. The body may mutate
shared scalar state, call functions and change scopes. A write to a member
slot held for this episode is outside the fragment. This restriction is
local to each actual transition. No commutativity of evaluations is used. -/

namespace Theseus.RollbackTrace
open Memory

inductive Edit (held : Nat → Prop) : Memory → Memory → Prop where
  | scopes : Edit held m {m with scopes := ss}
  | append : Edit held m {m with blocks := m.blocks.push b}
  | write : ¬held j → Edit held m {m with blocks := m.blocks.setIfInBounds j b}
  | owned : LocalEdit footprint m change → change m = .ok after →
      (∀ j, held j → ¬footprint j) → Edit held m after
  | tree : TreeTransition m key ids op (.ok after) →
      (∀ j, held j → j ≠ key.addr.block ∧ j ∉ ids) → Edit held m after
  | trans : Edit held m mid → Edit held mid after → Edit held m after

variable {held : Nat → Prop} {p : Program} {mode : Policy} {a : Addr}
  {m mid out : Memory} {b : Block} {j : Nat} {k : Code} {vs : Stack}

theorem Edit.keep (h : Edit held m out) (guarded : held j) (present : m.blocks[j]? = some (some b)) :
    out.blocks[j]? = some (some b) := by
  induction h with
  | scopes => exact present
  | append =>
    have lt := (Array.getElem?_eq_some_iff.mp present).choose
    simpa only [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt lt)] using present
  | @write i _ _ away =>
    have ne : i ≠ j := by rintro rfl; exact away guarded
    simpa [ne] using present
  | owned localEdit ok sep => exact ((localEdit.frame ok).keep j (sep j guarded)).trans present
  | tree changed sep =>
    obtain ⟨ne, outside⟩ := sep j guarded
    exact (changed.frame.2.2.2.2 j ne outside).trans present
  | trans _ _ left right => exact right (left present)

/-- Intervening steps exclude field transfers and automatic destructor
dispatch. Ordinary calls, writes and local handlers are possible. This
restriction is on the instruction being executed, not a classification
of the enclosing C++ expression. -/
def plain : Instr → Bool
  | .initField .. | .destroy .. => false
  | _ => true

inductive Body (p : Program) (mode : Policy) (held : Nat → Prop) :
    Code → Stack → Memory → Code → Stack → Memory → Prop where
  | refl {k : Code} {vs : Stack} {m : Memory} : Body p mode held k vs m k vs m
  | step {cmd : Instr} {k : Code} {vs : Stack} {m : Memory} {next : Code} {ws : Stack} {mid : Memory}
      {tail : Code} {us : Stack} {out : Memory} : plain cmd = true →
      Step p mode (.live (cmd :: k) vs m) (.live next ws mid) → Edit held m mid →
      Body p mode held next ws mid tail us out →
      Body p mode held (cmd :: k) vs m tail us out

theorem Body.run (h : Body p mode held k vs m tail us out) :
    Walk p mode (.live k vs m) [] (.live tail us out) ∧ Edit held m out := by
  induction h with
  | refl => exact ⟨.refl, .scopes⟩
  | @step cmd k vs m next ws mid _ _ _ ordinary step edit _ ih =>
    have silent : observe (.live (cmd :: k) vs m) (.live next ws mid) = [] := by
      cases cmd <;> first | rfl | contradiction
    exact ⟨by simpa only [silent, List.nil_append] using Walk.cons step ih.1, .trans edit ih.2⟩

/-- Track a real invocation through function entry. Receiver binding
may allocate fresh storage. The body starts in that new call frame. -/
structure Call (p : Program) (mode : Policy) (held : Nat → Prop)
    (d : String) (a : Addr) (k : Code) (vs : Stack) (m : Memory)
    (code : Code) (ws : Stack) (out : Memory) : Prop where
  launch : Step p mode (.live (.destroy d (.loc a) :: k) vs m) (.live code ws out)
  setup : ∃ during, m.beginDestruction (.loc a) = .ok during ∧ Edit held during out

/-- Separating the active dispatch from the body permits ordinary writes
to any other, unprotected storage, including the same scalar in two bodies. -/
theorem Call.enter {t : Ticket} (h : Call p mode held t.dtor t.addr k vs m code ws out)
    (protectedSlot : held t.addr.block) (live : t.Eligible m)
    (leaf : LeafAt m t) :
    Walk p mode (.live (t.instr :: k) vs m) [.entered t] (.live code ws out) ∧
    (∃ b, out.blocks[t.addr.block]? = some (some b) ∧ LeafBlock b ∧
      b.phase = .destroying ∧ b.generation = t.generation) ∧
    ∀ j, held j → j ≠ t.addr.block → ∀ c, m.blocks[j]? = some (some c) →
      out.blocks[j]? = some (some c) := by
  obtain ⟨b, hb, _, phase, gen, _, named, _⟩ := live
  obtain ⟨_, c, hc, shape⟩ := leaf
  rw [hb] at hc
  cases hc
  obtain ⟨during, beginStep, edit⟩ := h.setup
  have begun := (beginDestruction_spec hb beginStep).2.2.2.1
  have entry := edit.keep protectedSlot begun
  refine ⟨?_, ⟨_, entry, shape, rfl, gen⟩, ?_⟩
  · have visible : observe (.live (t.instr :: k) vs m) (.live code ws out) = [.entered t] := by
      simp [Ticket.instr, observe, hb, entry, named, phase, gen] <;> decide
    rw [← visible]
    exact Walk.single h.launch
  · intro j watched ne c present
    apply edit.keep watched
    simp only [beginDestruction, Bind.bind, Except.bind] at beginStep
    repeat' first | contradiction | split at beginStep
    all_goals cases beginStep; simpa [Ne.symm ne] using present

end Theseus.RollbackTrace
