import DynamicBank

noncomputable section
namespace Transfer.Dynamic
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method

structure Update (m : Memory) (a : Item) (out : Memory) (d : Item) (n : Nat) : Prop where
  scopes : out.scopes = m.scopes
  patch : Patch ledger.book [a] [d] m out n
  source : ∀ j, owns d j → owns a j ∨ m.blocks.size ≤ j

variable {m : Memory} {s : Item} {b : Bank} {x : Int} {j : Nat}

theorem Live.advanceTo (h : Live m s) (fits : Fits x) (band : b.accepts x) :
    Live (advance m s b x) (moved m s b x) := by
  have right := (Array.getElem?_eq_some_iff.mp h.right).choose
  have left := (Array.getElem?_eq_some_iff.mp h.left).choose
  refine ⟨(idle (Array.getElem?_eq_some_iff.mp h.zero).choose h.zeroFree).trans h.zero,
    dropped_runtime h.rt _, h.nz, h.movedForm fits band, ?_,?_,?_,?_,?_⟩
  · have ne : s.root ≠ b.address s := by cases b <;> simp only [Bank.address] <;> omega
    exact (advancedOff (j := s.root) (by omega) ne).trans ((h.retain (b := b) (by omega)).trans h.root)
  · cases b with
    | lo =>
      change (advance m s .lo x).blocks[s.root+1]? =
        some (some (member s.root 0 (some (m.blocks.size+3,x))))
      rw [advanced_before left]
      simp [writeNew,put,loc,Bank.address,released,dropped_size,left]
      rfl
    | hi =>
      have ne : s.root+1 ≠ Bank.hi.address s := by change s.root+1 ≠ s.root+2; omega
      exact (advancedOff left ne).trans ((h.retain (b := .hi) (by omega)).trans h.left)
  · cases b with
    | lo =>
      have ne : s.root+2 ≠ Bank.lo.address s := by change s.root+2 ≠ s.root+1; omega
      exact (advancedOff right ne).trans ((h.retain (b := .lo) (by omega)).trans h.right)
    | hi =>
      change (advance m s .hi x).blocks[s.root+2]? =
        some (some (member s.root 8 (some (m.blocks.size+3,x))))
      rw [advanced_before right]
      simp [writeNew,put,loc,Bank.address,released,dropped_size,right]
      rfl
  · cases b with
    | lo =>
      intro j y eq
      change some (m.blocks.size+3,x) = some (j,y) at eq
      cases eq
      exact ⟨by change s.root+2 < _; omega,advanced_fresh⟩
    | hi =>
      exact h.lower.keep (fun j eq =>
        have lt := (h.lower.data eq).1
        have ne : j ≠ Bank.hi.address s := Nat.ne_of_gt lt
        (advancedOff (h.lt (.inr (.inr (.inr (.inl eq))))) ne).trans
          (dropped_other _ (h.different eq)))
  · cases b with
    | lo =>
      exact h.upper.keep (fun j eq =>
        have lt := (h.upper.data eq).1
        have ne : j ≠ Bank.lo.address s := by change j ≠ s.root+1; omega
        (advancedOff (h.lt (.inr (.inr (.inr (.inr eq))))) ne).trans
          (dropped_other _ (fun lower => h.different lower eq)))
    | hi =>
      intro j y eq
      change some (m.blocks.size+3,x) = some (j,y) at eq
      cases eq
      exact ⟨by change s.root+2 < _; omega,advanced_fresh⟩

theorem funded (mem : owns (moved m s b x) j) : owns s j ∨ m.blocks.size ≤ j := by
  rcases mem with rfl|rfl|rfl|lower|upper
  · exact .inl (.inl rfl)
  · exact .inl (.inr (.inl rfl))
  · exact .inl (.inr (.inr (.inl rfl)))
  · cases b with
    | lo =>
      change some (m.blocks.size+3) = some j at lower
      cases lower
      exact .inr (by omega)
    | hi => exact .inl (.inr (.inr (.inr (.inl lower))))
  · cases b with
    | lo => exact .inl (.inr (.inr (.inr (.inr upper))))
    | hi =>
      change some (m.blocks.size+3) = some j at upper
      cases upper
      exact .inr (by omega)

theorem Live.edited (h : Live m s) (fits : Fits x) (band : b.accepts x) :
    Update m s (advance m s b x) (moved m s b x) 4 := by
  refine ⟨dropped_scopes _ _,⟨?_,advanced_size,
    fun j lt out => idle lt (fun mem => out (ledger_mem.mpr mem)),?_,?_⟩,fun _ => funded⟩
  · intro a ha
    cases List.mem_singleton.mp ha
    exact h.advanceTo fits band
  · intro j paid
    have mem := ledger_mem.mp paid
    have lt := h.lt mem
    rw [ledger_mem]
    rcases mem with rfl|rfl|rfl|lower|upper
    · exact .inl (.inl rfl)
    · exact .inl (.inr (.inl rfl))
    · exact .inl (.inr (.inr (.inl rfl)))
    · cases b with
      | lo =>
        have newer := (h.lower.data lower).1
        have ne : j ≠ Bank.lo.address s := by change j ≠ s.root+1; omega
        exact .inr ((advancedOff lt ne).trans (h.lower.ok.expired lower))
      | hi => exact .inl (.inr (.inr (.inr (.inl lower))))
    · cases b with
      | lo => exact .inl (.inr (.inr (.inr (.inr upper))))
      | hi =>
        have ne : j ≠ Bank.hi.address s := Nat.ne_of_gt (h.upper.data upper).1
        exact .inr ((advancedOff lt ne).trans (h.upper.ok.expired upper))
  · intro j z ge present
    have lt := (Array.getElem?_eq_some_iff.mp present).choose
    rw [advanced_size] at lt
    by_cases eq : j = m.blocks.size+3
    · subst j
      cases b with
      | lo => exact ledger_mem.mpr (.inr (.inr (.inr (.inl rfl))))
      | hi => exact ledger_mem.mpr (.inr (.inr (.inr (.inr rfl))))
    rw [advanced_small (by omega)] at present
    have empty := (Changes.holes (writeNew m s b) 3 (fun _ => False)).retired j
      (by rwa [write_size]) (Array.getElem?_eq_some_iff.mp present).choose
    cases present.symm.trans empty

end Transfer.Dynamic
