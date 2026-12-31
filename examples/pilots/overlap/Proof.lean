import Spec
import Theseus.Framework.DirectCall

namespace App
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable
open Scalar.Witness

theorem ready (xs : List Int) (src dst n : Nat) :
    callReady (caller xs) base xs src dst n [0,1,2,3] (arguments base src dst n).reverse [] := by
  exact ⟨rfl, by change 1 < 2; decide, Direct.witness xs,
    by change 2 + privateSlots ≤ 2^31; decide, rfl⟩

-- At a loop head, [lo, hi) is exactly the part already copied.
def partialCopy (xs : List Int) (src dst lo hi : Nat) (ys : List Int) : Prop :=
  ys.length = xs.length ∧ ∀ j, j < xs.length →
    ys[j]? = if dst + lo ≤ j ∧ j < dst + hi then xs[src + (j - dst)]? else xs[j]?

def transfer (ys : List Int) (src dst i : Nat) := ys.set (dst + i) (cell ys (src + i))

variable {xs ys : List Int} {src dst n lo hi i : Nat}

theorem start : partialCopy xs src dst i i xs := by
  refine ⟨rfl, fun j _ => ?_⟩
  rw [ite_eq_right (by omega)]

-- In either direction the next source must still hold its entry value.
theorem extend (dom : allowed xs src dst n) (part : partialCopy xs src dst lo hi ys)
    (index : i < n) (unread : src + i < dst + lo ∨ dst + hi ≤ src + i)
    (adjacent : (i = hi ∧ lo ≤ i) ∨ (i+1 = lo ∧ lo ≤ hi)) :
    partialCopy xs src dst (min lo i) (max hi (i+1)) (transfer ys src dst i) := by
  obtain ⟨_, sb, db⟩ := dom
  obtain ⟨len, part⟩ := part
  refine ⟨by simp [transfer, len], fun j hj => ?_⟩
  unfold transfer
  by_cases h : dst + i = j
  · subst j
    rw [List.getElem?_set_self (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
      ← cell_eq (by omega), part _ (by omega), ite_eq_right (by omega)]
  · rw [List.getElem?_set_ne h, part _ hj]
    split <;> split <;> first | rfl | omega

theorem forward (dom : allowed xs src dst n) (part : partialCopy xs src dst 0 i ys)
    (left : dst < src) (index : i < n) :
    partialCopy xs src dst 0 (i+1) (transfer ys src dst i) := by
  simpa using extend dom part index (by omega) (by omega)

theorem backward (dom : allowed xs src dst n) (part : partialCopy xs src dst i n ys)
    (right : ¬ dst < src) (index : 0 < i) (bound : i ≤ n) :
    partialCopy xs src dst (i-1) n (transfer ys src dst (i-1)) := by
  simpa only [Nat.min_eq_right (by omega : i-1 ≤ i), Nat.max_eq_left (by omega : i-1+1 ≤ n)]
    using extend dom part (i := i-1) (by omega) (by omega) (by omega)

def selected := cpp_select% (definition program symbol)
def args (a : Addr) (src dst n : Nat) :=
  Scalar.layoutOf selected (fun a _ (_ : Unit) => [.ptr a, .int src, .int dst, .int n]) a 0 ()

def sweep (xs : List Int) (src dst n : Nat) (back : Bool) : Loop (Nat × List Int) where
  valid s := s.1 ≤ n ∧
    if back then partialCopy xs src dst s.1 n s.2 else partialCopy xs src dst 0 s.1 s.2
  slots _ := 5
  locals s := [s.1, n, dst, src]
  data s := s.2
  rank s := if back then s.1 else n - s.1

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem move (c : Input) (dom : allowed xs src dst n)
    (room : c.caller.blocks.size + 5 ≤ 2^31) :
    let actual := args c.base src dst n
    Direct.Runs program c (Scalar.env actual) actual.length xs [selected.fn.body]
      (Direct.Returns 5 (copied xs src dst n)) := by
  have ⟨size, fromBound, toBound⟩ := dom
  have arity : (args c.base src dst n).length = 4 := rfl
  dsimp only
  direct_sweep
  apply Direct.Runs.branch (dst < src)
  case guard => direct_sweep
  case positive =>
    intro left
    direct_sweep
    direct_loop (sweep xs src dst n false) (0, xs)
    all_goals simp only [sweep, Bool.false_eq_true, ite_false]
    · exact ⟨Nat.zero_le _, start⟩
    · intro s valid
      direct_sweep
    · intro s valid running
      have len := valid.2.1
      direct_sweep
      refine ⟨(s.1+1, transfer s.2 src dst s.1), ⟨by dsimp; omega,
        forward dom valid.2 left (by omega)⟩, by dsimp; omega, rfl, rfl, rfl⟩
    · intro s valid done
      direct_sweep
      have endAt : s.1 = n := by omega
      exact ⟨_, rfl, rfl, endAt ▸ valid.2⟩
  case negative =>
    intro right
    direct_sweep
    direct_loop (sweep xs src dst n true) (n, xs)
    all_goals simp only [sweep, ite_true]
    · exact ⟨Nat.le_refl _, start⟩
    · intro s valid
      direct_sweep
    · intro s valid running
      have len := valid.2.1
      apply Direct.Runs.block
      apply Direct.Runs.decrease
      case hit => rfl
      case ty => rfl
      case old => rfl
      case result => rfl
      case room => unfold Logic.Fits; omega
      rw [predIndex running]
      direct_sweep
      refine ⟨(s.1-1, transfer s.2 src dst (s.1-1)), ⟨by dsimp; omega,
        backward dom valid.2 right running valid.1⟩, by dsimp; omega, rfl, rfl, rfl⟩
    · intro s valid done
      direct_sweep
      have finished := valid.2
      rw [done] at finished
      exact ⟨_, rfl, rfl, finished⟩

theorem result : Claim program := by
  refine ⟨⟨[4,7,9], 0, 1, 2, by unfold allowed; decide⟩,
    fun xs src dst n _ => ⟨_, _, _, ready xs src dst n⟩, ?_⟩
  intro m a xs src dst n i k vs order stack dom premises
  obtain ⟨runtime, _, view, room, gathered⟩ := premises
  exact Direct.call (post := copied xs src dst n) (cost := 5) (i := i) (k := k)
    selected (args a src dst n) rfl rfl (by decide) (by decide) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    runtime view room gathered (fun c hm ha => by subst m a; exact move c dom room)

-- The same call theorem on a left shift, a right shift, aliasing and a zero count.
def Returns (xs : List Int) (src dst n : Nat) (ys : List Int) : Prop :=
  ∃ out, intArray out base ys ∧ frame (caller xs) out base xs.length ∧
    Behavior.MustReach program
      (.live [.invoke ⟨.void, .prvalue, "move_range"⟩ symbol [0,1,2,3]]
        (arguments base src dst n).reverse (caller xs))
      (.live [] [.unit] out) (fun x y => RollbackTrace.observe x y = [])

theorem sample (dom : allowed xs src dst n) (expected : copied xs src dst n ys) :
    Returns xs src dst n ys := by
  obtain ⟨out, actual, got, data, kept, path⟩ := result.2.2 _ _ _ _ _ _
    ⟨.void, .prvalue, "move_range"⟩ [] _ _ _ dom (ready xs src dst n)
  have eq : ys = actual := by
    apply List.ext_getElem (expected.1.trans got.1.symm)
    intro j a b
    have pos := show j < xs.length from expected.1 ▸ a
    have e := (expected.2 j pos).trans (got.2 j pos).symm
    simpa only [List.getElem?_eq_getElem a, List.getElem?_eq_getElem b, Option.some.injEq] using e
  exact ⟨out, eq.symm ▸ data, kept, path⟩

example : Returns [4,7,9] 1 0 2 [7,9,9] ∧ Returns [4,7,9] 0 1 2 [4,4,7] ∧
    Returns [4,7,9] 1 1 2 [4,7,9] ∧ Returns [4,7,9] 3 0 0 [4,7,9] := by
  refine ⟨sample ?_ ?_, sample ?_ ?_, sample ?_ ?_, sample ?_ ?_⟩
  all_goals first | unfold allowed; decide | refine ⟨rfl, ?_⟩
  all_goals
    rintro (_|_|_|_) h <;> first | rfl | simp at h

end App
