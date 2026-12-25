import Spec
import Theseus.Interface.Exact

/-! Exact information bound for the repository's relational UTF-8 grammar.
The decoder only observes a prefix summary and the remaining list.
This checks the specification, not a SIMD translation or a C++ program. -/
namespace Theseus.Interface.UTF8
open App

inductive Residual where
  | ready | dead | one | two | three | e0 | ed | f0 | f4
  deriving DecidableEq, Repr

open Residual

def start (b : Nat) : Residual :=
  if b ≤ 0x7f then ready
  else if 0xc2 ≤ b ∧ b ≤ 0xdf then one
  else if b = 0xe0 then e0
  else if b = 0xed then ed
  else if 0xe1 ≤ b ∧ b ≤ 0xef then two
  else if b = 0xf0 then f0
  else if b = 0xf4 then f4
  else if 0xf1 ≤ b ∧ b ≤ 0xf3 then three
  else dead

def step (q : Residual) (b : Nat) : Residual :=
  match q with
  | ready => start b
  | dead => dead
  | one => if isUtf8Tail b then ready else dead
  | two => if isUtf8Tail b then one else dead
  | three => if isUtf8Tail b then two else dead
  | e0 => if 0xa0 ≤ b ∧ b ≤ 0xbf then one else dead
  | ed => if 0x80 ≤ b ∧ b ≤ 0x9f then one else dead
  | f0 => if 0x90 ≤ b ∧ b ≤ 0xbf then two else dead
  | f4 => if 0x80 ≤ b ∧ b ≤ 0x8f then two else dead

def Done1 (xs : List Nat) : Prop := ∃ b ys, xs = b :: ys ∧ isUtf8Tail b ∧ ValidUtf8 ys
def Done2 (xs : List Nat) : Prop := ∃ b ys, xs = b :: ys ∧ isUtf8Tail b ∧ Done1 ys

def remaining (q : Residual) (xs : List Nat) : Prop :=
  match q with
  | ready => ValidUtf8 xs
  | dead => False
  | one => Done1 xs
  | two => Done2 xs
  | three => ∃ b ys, xs = b :: ys ∧ isUtf8Tail b ∧ Done2 ys
  | e0 => ∃ b ys, xs = b :: ys ∧ (0xa0 ≤ b ∧ b ≤ 0xbf) ∧ Done1 ys
  | ed => ∃ b ys, xs = b :: ys ∧ (0x80 ≤ b ∧ b ≤ 0x9f) ∧ Done1 ys
  | f0 => ∃ b ys, xs = b :: ys ∧ (0x90 ≤ b ∧ b ≤ 0xbf) ∧ Done2 ys
  | f4 => ∃ b ys, xs = b :: ys ∧ (0x80 ≤ b ∧ b ≤ 0x8f) ∧ Done2 ys

private theorem head (b : Nat) (xs : List Nat) :
    ValidUtf8 (b::xs) ↔ remaining (start b) xs := by
  constructor
  · intro h
    have first : ∃ ch ys, ValidUtf8Char ch ∧ b :: xs = ch ++ ys ∧ ValidUtf8 ys := by
      generalize eq : b :: xs = zs at h
      cases h with
      | nil => cases eq
      | cons hc tail => exact ⟨_,_,hc,rfl,tail⟩
    obtain ⟨ch,ys,hc,eq,tail⟩ := first
    cases hc with
    | one ok =>
      simp at eq; rcases eq with ⟨rfl,rfl⟩
      simp [isUtf8_1] at ok
      simp [start, ok, remaining, tail]
    | two ok =>
      simp at eq; rcases eq with ⟨rfl,rfl⟩
      simp [isUtf8_2] at ok
      have tag : start b = one := by unfold start; split <;> first | omega | (split <;> first | rfl | omega)
      rw [tag]
      exact ⟨_,_,rfl,ok.2,tail⟩
    | @three _ c d ok =>
      simp at eq; rcases eq with ⟨rfl,rfl⟩
      simp [isUtf8_3, isUtf8Tail] at ok
      unfold start
      split
      · omega
      split
      · omega
      split
      · exact ⟨_,_,rfl,by omega,_,_,rfl,by simp [isUtf8Tail]; omega,tail⟩
      split
      · exact ⟨_,_,rfl,by omega,_,_,rfl,by simp [isUtf8Tail]; omega,tail⟩
      split
      · exact ⟨_,_,rfl,by simp [isUtf8Tail]; omega,_,_,rfl,by simp [isUtf8Tail]; omega,tail⟩
      · omega
    | @four _ c d e ok =>
      simp at eq; rcases eq with ⟨rfl,rfl⟩
      simp [isUtf8_4, isUtf8Tail] at ok
      have rest : Done2 (d :: e :: ys) :=
        ⟨_,_,rfl,by simp [isUtf8Tail]; omega,_,_,rfl,by simp [isUtf8Tail]; omega,tail⟩
      unfold start
      split
      · omega
      split
      · omega
      split
      · omega
      split
      · omega
      split
      · omega
      split
      · exact ⟨_,_,rfl,by omega,rest⟩
      split
      · exact ⟨_,_,rfl,by omega,rest⟩
      split
      · exact ⟨_,_,rfl,by simp [isUtf8Tail]; omega,rest⟩
      · omega
  · unfold start
    split
    · intro h
      exact ValidUtf8.cons (ch := [b]) (.one (by simp [isUtf8_1]; omega)) h
    split
    · rintro ⟨c,ys,rfl,ok,tail⟩
      exact ValidUtf8.cons (ch := [b,c]) (.two (by simp [isUtf8_2,ok]; omega)) tail
    split
    · rintro ⟨c,_,rfl,ok,d,ys,rfl,hd,tail⟩
      exact ValidUtf8.cons (ch := [b,c,d]) (.three (by simp [isUtf8_3,hd]; omega)) tail
    split
    · rintro ⟨c,_,rfl,ok,d,ys,rfl,hd,tail⟩
      exact ValidUtf8.cons (ch := [b,c,d]) (.three (by simp [isUtf8_3,hd]; omega)) tail
    split
    · rintro ⟨c,_,rfl,ok,d,ys,rfl,hd,tail⟩
      exact ValidUtf8.cons (ch := [b,c,d]) (.three (by simp [isUtf8_3,hd,ok]; omega)) tail
    split
    · rintro ⟨c,_,rfl,ok,d,_,rfl,hd,e,ys,rfl,he,tail⟩
      exact ValidUtf8.cons (ch := [b,c,d,e]) (.four (by simp [isUtf8_4,hd,he]; omega)) tail
    split
    · rintro ⟨c,_,rfl,ok,d,_,rfl,hd,e,ys,rfl,he,tail⟩
      exact ValidUtf8.cons (ch := [b,c,d,e]) (.four (by simp [isUtf8_4,hd,he]; omega)) tail
    split
    · rintro ⟨c,_,rfl,ok,d,_,rfl,hd,e,ys,rfl,he,tail⟩
      exact ValidUtf8.cons (ch := [b,c,d,e]) (.four (by simp [isUtf8_4,hd,he,ok]; omega)) tail
    · exact False.elim

private theorem peel (b : Nat) (xs : List Nat) (P : Nat → Prop) (Q : List Nat → Prop) :
    (∃ c ys, b::xs = c::ys ∧ P c ∧ Q ys) ↔ P b ∧ Q xs := by
  constructor
  · rintro ⟨c, ys, heq, h, t⟩
    cases heq
    exact ⟨h,t⟩
  · exact fun h => ⟨b,xs,rfl,h⟩

theorem consume (q : Residual) (b : Nat) (xs : List Nat) :
    remaining q (b::xs) ↔ remaining (step q b) xs := by
  cases q with
  | ready => exact head b xs
  | dead => exact Iff.rfl
  | _ =>
    simp only [step]
    split
    · rename_i h
      simp only [remaining, Done2, Done1, peel, h, true_and]
    · rename_i h
      simp only [remaining, Done2, Done1, peel, h, Bool.false_eq_true, false_and]

def summary (xs : List Nat) : Residual := xs.foldl step ready

def accepts (q : Residual) (ys : List Nat) : Bool := decide (ys.foldl step q = ready)

theorem scan (q : Residual) (xs : List Nat) :
    remaining q xs ↔ accepts q xs = true := by
  induction xs generalizing q with
  | nil =>
    cases q <;> simp [remaining, accepts, Done1, Done2, ValidUtf8.nil]
  | cons b xs ih => exact (consume q b xs).trans (ih (step q b))

theorem stream (xs ys : List Nat) :
    ValidUtf8 (xs ++ ys) ↔ accepts (summary xs) ys = true := by
  change remaining ready (xs ++ ys) ↔ _
  rw [scan]
  simp only [summary, accepts, List.foldl_append]
  exact Iff.rfl

/-- A state reached by each of the nine representatives. -/
def reprPrefix : Residual → List Nat
  | ready => []
  | dead => [0x80]
  | one => [0xc2]
  | two => [0xe1]
  | three => [0xf1]
  | e0 => [0xe0]
  | ed => [0xed]
  | f0 => [0xf0]
  | f4 => [0xf4]

theorem allReached (q : Residual) : summary (reprPrefix q) = q := by
  cases q <;> rfl

/-- Six suffixes distinguish the nine states. -/
def probes : List (List Nat) :=
  [[],[0x80],[0x80,0x80],[0xa0,0x80],[0x80,0x80,0x80],[0x90,0x80,0x80]]

theorem separate (a b : Residual) :
    probes.map (accepts a) = probes.map (accepts b) → a = b := by
  cases a <;> cases b <;> decide

/-- A view is sufficient iff a decoder using just that view and the suffix
can decide validity of every concatenation. -/
def Sufficient {O : Type} (view : List Nat → O) :=
  ∃ d : O → List Nat → Bool, ∀ xs ys, ValidUtf8 (xs ++ ys) ↔ d (view xs) ys = true

theorem nineSuffice : Sufficient summary := ⟨accepts, stream⟩

theorem mustDistinguish {O : Type} (view : List Nat → O) (ok : Sufficient view)
    (xs ys : List Nat) (eq : view xs = view ys) : summary xs = summary ys := by
  obtain ⟨d,h⟩ := ok
  apply separate
  apply List.map_congr_left
  intro z _
  have hiff := (stream xs z).symm.trans ((h xs z).trans
    ((show d (view xs) z = true ↔ d (view ys) z = true by rw [eq]).trans
      ((h ys z).symm.trans (stream ys z))))
  exact Bool.eq_iff_iff.mpr hiff

/-- An injection from a nine-constructor type into every sufficient range. -/
theorem nineNecessary {O : Type} (view : List Nat → O) (ok : Sufficient view) :
    ∀ a b, view (reprPrefix a) = view (reprPrefix b) → a = b := by
  intro a b eq
  simpa only [allReached] using mustDistinguish view ok _ _ eq

/-- Concrete diagnostic for any summary merging these two prefixes. -/
theorem mergedLead {O : Type} (view : List Nat → O)
    (same : view [0xe0] = view [0xe1]) : ¬ Sufficient view := by
  intro ok
  have h := nineNecessary view ok e0 two same
  cases h

theorem witness :
    ¬ ValidUtf8 [0xe0,0x80,0x80] ∧ ValidUtf8 [0xe1,0x80,0x80] := by
  constructor
  · exact fun h => (by decide : accepts (summary [0xe0]) [0x80,0x80] ≠ true)
      ((stream [0xe0] [0x80,0x80]).mp h)
  · exact (stream [0xe1] [0x80,0x80]).mpr rfl

#print axioms nineSuffice
#print axioms nineNecessary
#print axioms witness
end Theseus.Interface.UTF8
