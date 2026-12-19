import LagHeap

noncomputable section
namespace Transfer.Lag
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method Iris

def moved (m : Memory) (s : Item) (x : Int) : Item :=
  {s with model := sample.update m.blocks.size s.model x}
def released (m : Memory) (s : Item) := dropped m (ref s.model.1)
def shift (m : Memory) (s : Item) :=
  put (released m s) (loc (s.root+1)) (member s.root 0 s.model.1) (value s.model.2)
def writeNew (m : Memory) (s : Item) :=
  put (shift m s) (loc (s.root+2)) (member s.root 8 s.model.2) (.ptr (loc (m.blocks.size+3)))
def advance (m : Memory) (s : Item) (x : Int) :=
  Fresh.pushed (padded (writeNew m s) 3) x

variable {m : Memory} {s : Item} {x : Int} {j : Nat}

theorem shift_size : (shift m s).blocks.size = m.blocks.size := by
  simp [shift,put,released,dropped_size]

theorem write_size : (writeNew m s).blocks.size = m.blocks.size := by
  simp [writeNew,put,shift_size]

theorem scopes : (advance m s x).scopes = m.scopes := dropped_scopes _ _

theorem advanced_size : (advance m s x).blocks.size = m.blocks.size+4 := by
  simp [advance,Fresh.pushed,Dynamic.install,show ∀ m, (padded m 3).blocks.size = m.blocks.size+3 from
    fun m => Object.holes_size m.blocks 3,write_size]

theorem advanced_small (lt : j < m.blocks.size+3) :
    (advance m s x).blocks[j]? = (padded (writeNew m s) 3).blocks[j]? := by
  simp [advance,Fresh.pushed,Dynamic.install,Array.getElem?_push,
    show ∀ m, (padded m 3).blocks.size = m.blocks.size+3 from fun m => Object.holes_size m.blocks 3,
    write_size,Nat.ne_of_lt lt]

theorem advanced_fresh :
    (advance m s x).blocks[m.blocks.size+3]? = some (some (Fresh.scalar x)) := by
  simp only [advance,Fresh.pushed,Dynamic.install,Array.getElem?_push,
    show ∀ m, (padded m 3).blocks.size = m.blocks.size+3 from fun m => Object.holes_size m.blocks 3,write_size,↓reduceIte]

theorem advanced_before (lt : j < m.blocks.size) :
    (advance m s x).blocks[j]? = (writeNew m s).blocks[j]? :=
  (advanced_small (by omega)).trans (Object.holes_at (by rwa [write_size]) 3)

theorem advancedOff (lt : j < m.blocks.size) (l : j ≠ s.root+1) (r : j ≠ s.root+2) :
    (advance m s x).blocks[j]? = (released m s).blocks[j]? := by
  rw [advanced_before lt]
  simp [writeNew,shift,put,loc,Ne.symm l,Ne.symm r]

theorem idle (lt : j < m.blocks.size) (outside : ¬ owns s j) :
    (advance m s x).blocks[j]? = m.blocks[j]? := by
  simp only [owns,not_or] at outside
  rw [advancedOff lt outside.2.1 outside.2.2.1]
  exact dropped_other _ outside.2.2.2.1

theorem Live.retain (h : Live m s) (small : j ≤ s.root+2) :
    (released m s).blocks[j]? = m.blocks[j]? :=
  dropped_other _ (fun eq => Nat.not_le.mpr (h.old.data eq).1 small)

theorem Live.movedForm (h : Live m s) (fits : Fits x) : legal (moved m s x).model := by
  have prior : ∀ j, ref s.model.2 = some j → j < m.blocks.size :=
    fun j eq => h.lt (.inr (.inr (.inr (.inr eq))))
  have form := h.form
  change legal (s.model.2, some (m.blocks.size+3,x))
  generalize s.model = z at prior form ⊢
  rcases z with ⟨_|⟨i,y⟩,_|⟨j,w⟩⟩ <;> simp [legal,ref,fits] at prior form ⊢ <;> grind

theorem Live.advanceTo (h : Live m s) (fits : Fits x) :
    Live (advance m s x) (moved m s x) := by
  have right := (Array.getElem?_eq_some_iff.mp h.right).choose
  have left := (Array.getElem?_eq_some_iff.mp h.left).choose
  refine ⟨(idle (Array.getElem?_eq_some_iff.mp h.zero).choose h.zeroFree).trans h.zero,
    dropped_runtime h.rt _, h.nz, h.movedForm fits, ?_,?_,?_,?_,?_⟩
  · exact (advancedOff (j := s.root) (s := s) (by omega) (by omega) (by omega)).trans ((h.retain (by omega)).trans h.root)
  · change (advance m s x).blocks[s.root+1]? = some (some (member s.root 0 s.model.2))
    rw [advanced_before left]
    simp [writeNew,shift,put,loc,released,dropped_size,left]
    rfl
  · change (advance m s x).blocks[s.root+2]? =
      some (some (member s.root 8 (some (m.blocks.size+3,x))))
    rw [advanced_before right]
    simp [writeNew,put,loc,shift_size,right]
    rfl
  · exact h.newest.keep (fun j eq =>
      have newer := (h.newest.data eq).1
      (advancedOff (h.lt (.inr (.inr (.inr (.inr eq))))) (by omega) (by omega)).trans
        (dropped_other _ (fun old => h.different old eq)))
  · intro j y eq
    change some (m.blocks.size+3,x) = some (j,y) at eq
    cases eq
    exact ⟨by change s.root+2 < _; omega,advanced_fresh⟩

theorem funded (mem : owns (moved m s x) j) : owns s j ∨ m.blocks.size ≤ j := by
  rcases mem with rfl|rfl|rfl|last|new
  · exact .inl (.inl rfl)
  · exact .inl (.inr (.inl rfl))
  · exact .inl (.inr (.inr (.inl rfl)))
  · exact .inl (.inr (.inr (.inr (.inr last))))
  · change some (m.blocks.size+3) = some j at new
    cases new
    exact .inr (by omega)

theorem Live.edited (h : Live m s) (fits : Fits x) :
    Patch ledger.book [s] [moved m s x] m (advance m s x) 4 := by
  refine ⟨?_,advanced_size,fun j lt out => idle lt (fun mem => out (ledger_mem.mpr mem)),?_,?_⟩
  · intro a ha
    cases List.mem_singleton.mp ha
    exact h.advanceTo fits
  · intro j paid
    have mem := ledger_mem.mp paid
    have lt := h.lt mem
    rw [ledger_mem]
    rcases mem with rfl|rfl|rfl|old|newest
    · exact .inl (.inl rfl)
    · exact .inl (.inr (.inl rfl))
    · exact .inl (.inr (.inr (.inl rfl)))
    · have newer := (h.old.data old).1
      exact .inr ((advancedOff lt (by omega) (by omega)).trans (h.old.ok.expired old))
    · exact .inl (.inr (.inr (.inr (.inl newest))))
  · intro j b ge present
    have lt := (Array.getElem?_eq_some_iff.mp present).choose
    rw [advanced_size] at lt
    by_cases eq : j = m.blocks.size+3
    · subst j
      exact ledger_mem.mpr (.inr (.inr (.inr (.inr rfl))))
    rw [advanced_small (by omega)] at present
    have empty := (Changes.holes (writeNew m s) 3 (fun _ => False)).retired j
      (by rwa [write_size]) (Array.getElem?_eq_some_iff.mp present).choose
    cases present.symm.trans empty
end Transfer.Lag
