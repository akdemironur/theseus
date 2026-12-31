import Theseus.Grouping.Model

/-! A finite search with an unbounded conclusion. An obstruction eliminates
even a relaxation in which identical pairs at different sizes may choose
different answers. For a positive result we also check one consistent table. -/
namespace Theseus.Grouping

abbrev Numerator := Nat → Nat → Int

def Denotes (p : Program) (name : String) (f : Numerator) :=
  ∀ a b, Reaches p .all (call name a b) (.final (.normal (f a b))) ∧
    ∀ z, Reaches p .all (call name a b) (.final (.normal z)) → z = f a b

def options (d : Nat) (z : Int) : List Nat :=
  if z < 0 then [] else
    [z.toNat / d, (z.toNat + d - 1) / d].eraseDups.filter (· ≤ d)

variable {p : Program} {name : String} {f : Numerator} {d a b c n seed : Nat}

theorem allowed_iff (h : Denotes p name f) :
    Allowed p name d a b c ↔ c ∈ options d (f a b) := by
  have e : Allowed p name d a b c ↔ c ≤ d ∧ 0 ≤ f a b ∧
      (c = (f a b).toNat / d ∨ c = ((f a b).toNat + d - 1) / d) := by
    constructor
    · rintro ⟨le,z,path,rest⟩
      rw [(h a b).2 z path] at rest
      exact ⟨le,rest⟩
    · rintro ⟨le,rest⟩
      exact ⟨le,_,(h a b).1,rest⟩
  rw [e]
  unfold options
  split
  · rename_i neg; simp [Int.not_le.mpr neg]
  · rename_i pos
    simp [List.mem_eraseDups, Int.le_of_not_gt pos, and_comm]

def readLevel (xs : List Nat) (i : Nat) := xs[i]?.getD 0

/-- Split k+2 leaves after i+1 leaves. All k+1 such splits matter. -/
def nextValues (f : Numerator) (d k : Nat) (xs : List Nat) :=
  let choices := fun i => options d (f (readLevel xs i) (readLevel xs (k-i)))
  (choices 0).filter fun v => (List.range (k+1)).all fun i => (choices i).contains v

def histories (f : Numerator) (d seed : Nat) : Nat → List (List Nat)
  | 0 => [[seed]]
  | k+1 => (histories f d seed k).flatMap fun xs =>
      (nextValues f d k xs).map fun v => xs ++ [v]

private theorem read_map {i k : Nat} {g : Nat → Nat} (lt : i < k) :
    readLevel ((List.range k).map g) i = g i := by
  simp [readLevel, lt]

theorem necessary (h : Denotes p name f) (ok : Possible p name d seed (n+1)) :
    histories f d seed n ≠ [] := by
  obtain ⟨_,op,g,first,steps⟩ := ok
  have keep : ∀ k ≤ n, (List.range (k+1)).map g ∈ histories f d seed k := by
    intro k
    induction k with
    | zero => intro; simp [histories, List.range_succ, first]
    | succ k ih =>
      intro hk
      let xs := (List.range (k+1)).map g
      have mem (i : Nat) (hi : i < k+1) :
          g (k+1) ∈ options d (f (readLevel xs i) (readLevel xs (k-i))) := by
        unfold xs
        rw [read_map hi, read_map (by omega : k-i < k+1), ← allowed_iff h]
        have step := (steps i (k-i) (by omega)).2
        rwa [show i + (k-i) + 1 = k+1 by omega] at step
      rw [histories, List.mem_flatMap]
      refine ⟨xs, ih (by omega), List.mem_map.mpr ⟨g (k+1), ?_, ?_⟩⟩
      · exact List.mem_filter.mpr ⟨mem 0 (by omega),List.all_eq_true.mpr fun i hi =>
          List.contains_iff_mem.mpr (mem i (List.mem_range.mp hi))⟩
      · rw [List.range_succ, List.map_append]; rfl
  exact List.ne_nil_of_mem (keep n (by omega))

/-- The first occurrence of a code suffices to propose a deterministic
    operation. Every split, including repeated codes, is checked below. -/
def table (xs : List Nat) (a b : Nat) : Nat :=
  readLevel xs (xs.idxOf a + xs.idxOf b + 1)

def checks (f : Numerator) (d seed n : Nat) (xs : List Nat) : Bool :=
  seed ≤ d && readLevel xs 0 == seed &&
    (List.range n).all fun i => (List.range (n-i-1)).all fun j =>
      let a := readLevel xs i
      let b := readLevel xs j
      let c := readLevel xs (i+j+1)
      table xs a b == c && (options d (f a b)).contains c

theorem sufficient (h : Denotes p name f) {xs : List Nat} (ok : checks f d seed n xs) :
    Possible p name d seed n := by
  simp only [checks, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, List.contains_iff_mem] at ok
  refine ⟨ok.1.1, table xs, readLevel xs, ok.1.2, ?_⟩
  intro i j hij
  rw [allowed_iff h]
  exact ok.2 i (by omega) j (by omega)

/-- Associativity on the bounded domain implies agreement at every root
    split of a stack of identical leaves, at arbitrary lengths. -/
theorem powers (h : HasAssociative p name d) (hs : seed ≤ d) :
    Possible p name d seed n := by
  obtain ⟨mix, legal, assoc⟩ := h
  let level : Nat → Nat := Nat.rec seed (fun _ x => mix x seed)
  have bound (k : Nat) : level k ≤ d := by
    induction k with
    | zero => exact hs
    | succ k ih => exact (legal _ _ ih hs).1
  have split (i j : Nat) : mix (level i) (level j) = level (i+j+1) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change mix (level i) (mix (level j) seed) = mix (level (i+j+1)) seed
      rw [← assoc _ _ _ (bound i) (bound j) hs, ih]
  refine ⟨hs, mix, level, rfl, fun i j _ => ⟨split i j, ?_⟩⟩
  rw [← split i j]
  exact legal _ _ (bound i) (bound j)

theorem sharp (h : Denotes p name f) {xs : List Nat}
    (lo : checks f d seed n xs) (hi : histories f d seed n = []) :
    Possible p name d seed n ∧ ¬ Possible p name d seed (n+1) ∧
    ¬ HasAssociative p name d := by
  have yes := sufficient h lo
  have no : ¬ Possible p name d seed (n+1) := fun more => necessary h more hi
  exact ⟨yes, no, fun assoc => no (powers assoc yes.1)⟩

end Theseus.Grouping
