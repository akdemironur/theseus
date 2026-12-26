import Model
import Theseus.Interface.Cursor

namespace App
open Theseus.Induction

def cursor : Cursor scan where
  index := Head.i
  size q := q.data.length
  first _ := rfl
  test _ _ := decide_eq_true_iff
  step _ _ _ := rfl

theorem cancellable : cursor.Cancellable := by
  constructor
  · rintro q ⟨i,a⟩ ⟨k,b⟩ _ eq _ same
    change i = k at eq
    subst k
    simpa [scan, advance] using same
  · rintro q ⟨i,a⟩ ⟨k,b⟩ _ last last' ok ok'
    simp [cursor, scan] at last last' ok ok'
    simp [last, last', ok, ok']

theorem position_eq (q : Input) (i : Nat) (hi : i ≤ q.data.length) :
    position scan q i = ⟨i,objective (q.data.take i) q.key⟩ := by
  induction i with
  | zero => simp [position, scan, objective]
  | succ i ih =>
    have lt : i < q.data.length := hi
    have hit : q.data[i]? = some q.data[i] := List.getElem?_eq_getElem lt
    rw [position, ih (by omega)]
    simp only [scan, advance, objective, hit, Option.some.injEq,
      Theseus.Framework.Buffer.Scalar.countStep _ _ lt]

variable {K : Type}

/-- An input summary that cannot inspect count must determine the prefix
count. Conversely, this property alone lets it express any valid invariant
on legal cuts. -/
theorem summary_iff (j : Inv) (ok : Valid scan j) (key : Input → Nat → K) :
    cursor.Uses key j ↔ ∀ x y i, scan.allowed x → scan.allowed y →
      i ≤ x.data.length → i ≤ y.data.length → key x i = key y i →
      objective (x.data.take i) x.key = objective (y.data.take i) y.key := by
  rw [cursor.uses_iff cancellable key ok]
  unfold Cursor.Determines
  apply forall_congr'; intro x
  apply forall_congr'; intro y
  apply forall_congr'; intro i
  constructor <;> intro f hx hy lx ly e <;>
    simpa only [position_eq x i lx, position_eq y i ly, Head.mk.injEq, true_and] using f hx hy lx ly e

def whole (mark : Input → K) (x : Input) (_ : Nat) :=
  (x.data.length, x.key, objective x.data x.key, mark x)

/-- Even with total count, size and key given for free, a summary fixed
for the entire call must distinguish every difference in match positions. -/
theorem static_recovers (j : Inv) (ok : Valid scan j) (mark : Input → K)
    (uses : cursor.Uses (whole mark) j) (x y : Input) (hx : scan.allowed x) (hy : scan.allowed y)
    (same : whole mark x 0 = whole mark y 0) (i : Nat) (lx : i < x.data.length)
    (ly : i < y.data.length) : x.data[i] = x.key ↔ y.data[i] = y.key := by
  have point := (summary_iff j ok _).mp uses x y
  have prior := point i hx hy (by omega) (by omega) same
  have next := point (i+1) hx hy lx ly same
  unfold objective at prior next
  rw [Theseus.Framework.Buffer.Scalar.countStep _ _ lx,
    Theseus.Framework.Buffer.Scalar.countStep _ _ ly] at next
  split at next <;> split at next <;> first | omega | simp_all

/-- Pair each bit with its complement in the second half. All 2^m
arrays have length 2m, key 7 and exactly m matches. -/
def encode (bits : List Bool) : Input :=
  ⟨bits.map (fun b => if b then 7 else 4) ++
   bits.map (fun b => if b then 4 else 7), 7⟩

theorem encoded_length (bs : List Bool) : (encode bs).data.length = 2 * bs.length := by
  simp [encode]; omega

theorem encoded_total (bs : List Bool) :
    objective (encode bs).data (encode bs).key = bs.length := by
  simp only [objective, encode, List.count_append]
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp <;> omega

theorem encoded_allowed {m : Nat} (fits : 2*m ≤ 2147483647)
    (bs : List Bool) (len : bs.length = m) : scan.allowed (encode bs) := by
  apply decide_eq_true
  unfold allowed
  rwa [encoded_length, len]

/-- At least 2^m distinct values for a summary fixed at entry. This
counts logical distinctions, not runtime storage of the C++ program. -/
theorem static_capacity (j : Inv) (ok : Valid scan j) (mark : Input → K)
    (uses : cursor.Uses (whole mark) j) (m : Nat) (fits : 2*m ≤ 2147483647) :
    Function.Injective (fun bs : Fin m → Bool => mark (encode (List.ofFn bs))) := by
  intro a b same
  have h : whole mark (encode (List.ofFn a)) 0 = whole mark (encode (List.ofFn b)) 0 := by
    simp only [whole, encoded_length, encoded_total, List.length_ofFn]
    rw [show mark (encode (List.ofFn a)) = mark (encode (List.ofFn b)) from same]
    rfl
  funext i
  have bit := static_recovers j ok mark uses _ _
    (encoded_allowed fits _ List.length_ofFn) (encoded_allowed fits _ List.length_ofFn)
    h i.val (by rw [encoded_length, List.length_ofFn]; omega)
      (by rw [encoded_length, List.length_ofFn]; omega)
  simp only [encode] at bit
  rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp),
    List.getElem_map, List.getElem_map, List.getElem_ofFn, List.getElem_ofFn] at bit
  cases ea : a i <;> cases eb : b i <;> simp [ea, eb] at bit ⊢

def progress (mark : Input → Nat → K) (x : Input) (i : Nat) :=
  (x.data.length, x.key, objective x.data x.key, mark x i)

def staircase {m : Nat} (k : Fin (m+1)) :=
  List.replicate k.val true ++ List.replicate (m-k.val) false

theorem staircase_length {m : Nat} (k : Fin (m+1)) : (staircase k).length = m := by
  simp [staircase]; omega

theorem middle {m : Nat} (k : Fin (m+1)) :
    objective ((encode (staircase k)).data.take m) (encode (staircase k)).key = k.val := by
  simp only [encode, objective]
  rw [List.take_append_of_le_length (by rw [List.length_map, staircase_length])]
  rw [List.take_of_length_le (by rw [List.length_map, staircase_length])]
  simp [staircase, List.count_replicate]

/-- An index-dependent summary needs m+1 distinct values at the midpoint,
even when the same metadata is given for free. -/
theorem adaptive_capacity (j : Inv) (ok : Valid scan j) (mark : Input → Nat → K)
    (uses : cursor.Uses (progress mark) j) (m : Nat) (fits : 2*m ≤ 2147483647) :
    Function.Injective (fun k : Fin (m+1) => mark (encode (staircase k)) m) := by
  intro a b same
  have h : progress mark (encode (staircase a)) m = progress mark (encode (staircase b)) m := by
    simp only [progress, encoded_length, encoded_total, staircase_length]
    rw [show mark (encode (staircase a)) m = mark (encode (staircase b)) m from same]
    rfl
  have eq := (summary_iff j ok _).mp uses _ _ m
    (encoded_allowed fits _ (staircase_length _)) (encoded_allowed fits _ (staircase_length _))
    (by rw [encoded_length, staircase_length]; omega)
    (by rw [encoded_length, staircase_length]; omega) h
  rw [middle, middle] at eq
  exact Fin.ext eq

def prefixKey (x : Input) (i : Nat) := objective (x.data.take i) x.key

theorem adaptive_suffices (j : Inv) (ok : Valid scan j) : cursor.Uses prefixKey j :=
  (summary_iff j ok _).mpr (by intros; assumption)

theorem adaptive_range (bits : List Bool) (i : Nat) :
    prefixKey (encode bits) i ≤ bits.length := by
  have h := encoded_total bits
  unfold objective at h
  rw [← List.take_append_drop i (encode bits).data, List.count_append] at h
  exact h ▸ Nat.le_add_right _ _

end App
