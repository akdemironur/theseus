import Tasks
import Theseus.Framework.DirectCall

namespace App
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable
open Scalar.Witness

theorem ready (xs : List Int) :
    callReady (caller xs) base xs [0,1] (arguments base xs).reverse [] := by
  exact ⟨rfl, by change 1 < 2; decide, Direct.witness xs,
    by change 2 + privateSlots ≤ 2^31; decide, rfl⟩

-- The only unclassified cells are those in [mid, hi).
def zones (ys : List Int) (lo mid hi : Nat) : Prop :=
  lo ≤ mid ∧ mid ≤ hi ∧ hi ≤ ys.length ∧
  Each ys (fun i v => (i < lo → v = 0) ∧
    (lo ≤ i → i < mid → v = 1) ∧ (hi ≤ i → v = 2))

abbrev Cursor := List Int × Nat × Nat × Nat × Int

def sweep (xs : List Int) : Loop Cursor where
  valid s := (s.1.Perm xs ∧ allowed s.1) ∧ zones s.1 s.2.1 s.2.2.1 s.2.2.2.1
  slots _ := 6
  locals s := [s.2.2.2.2, ↑s.2.2.2.1, ↑s.2.2.1, ↑s.2.1, ↑xs.length]
  data s := s.1
  rank s := s.2.2.2.1 - s.2.2.1

theorem swap_cells (ys : List Int) (i j : Nat) :
    App.swap ys i j = (ys.set i (cell ys j)).set j (cell ys i) := rfl

def selected := cpp_select% (definition program symbol)
def args (a : Addr) (xs : List Int) :=
  Scalar.layoutOf selected (fun a n (_ : Unit) => [.ptr a, .int n]) a xs.length ()

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem sort (c : Input) (xs : List Int) (dom : allowed xs)
    (room : c.caller.blocks.size + 6 ≤ 2^31) :
    let actual := args c.base xs
    Direct.Runs program c (Scalar.env actual) actual.length xs [selected.fn.body]
      (Direct.Returns 6 (sorted xs)) := by
  have arity : (args c.base xs).length = 2 := rfl
  dsimp only
  direct_sweep
  direct_loop (sweep xs) (xs, 0, 0, xs.length, 0)
  all_goals simp only [sweep, zones]
  · exact ⟨⟨List.Perm.refl _, dom⟩, by omega, by omega, by omega, by mut_pointwise⟩
  · intro s valid
    direct_sweep
  · intro s valid running
    have len := valid.1.2.1
    have colors : Elements s.1 (fun v => 0 ≤ v ∧ v ≤ 2) := valid.1.2.2
    mut_unpack
    direct_sweep
    apply Direct.Runs.branch (cell s.1 s.2.2.1 < 1)
    case guard => direct_sweep
    case positive =>
      intro red
      direct_sweep
      refine ⟨(App.swap s.1 s.2.1 s.2.2.1, s.2.1+1, s.2.2.1+1,
        s.2.2.2.1, cell s.1 s.2.1), ?_, by dsimp; omega, rfl, rfl, rfl⟩
      refine ⟨TaskResults.Preserve xs _ _ _ dom valid.1.1 (by omega) (by omega), ?_⟩
      simp only [swap_cells, List.length_set]
      exact ⟨by omega, by omega, by omega, by mut_pointwise⟩
    case negative =>
      intro notRed
      direct_sweep
      apply Direct.Runs.branch (cell s.1 s.2.2.1 < 2)
      case guard => direct_sweep
      case positive =>
        intro white
        direct_sweep
        exact ⟨(s.1, s.2.1, s.2.2.1+1, s.2.2.2.1, s.2.2.2.2),
          ⟨valid.1, by dsimp; omega, by dsimp; omega, valid.2.2.2.1, by mut_pointwise⟩,
          by dsimp; omega, rfl, rfl, rfl⟩
      case negative =>
        intro blue
        direct_sweep
        refine ⟨(App.swap s.1 (s.2.2.2.1-1) s.2.2.1, s.2.1, s.2.2.1,
          s.2.2.2.1-1, cell s.1 (s.2.2.2.1-1)), ?_, by dsimp; omega, ?_, rfl, rfl⟩
        · refine ⟨TaskResults.Preserve xs _ _ _ dom valid.1.1 (by omega) (by omega), ?_⟩
          simp only [swap_cells, List.length_set]
          exact ⟨by omega, by omega, by omega, by mut_pointwise⟩
        · repeat rw [predIndex (by omega)] <;> try rfl
  · intro s valid done
    mut_unpack
    direct_sweep
    refine ⟨_, rfl, rfl, ?_, valid.1.1⟩
    apply pairwise
    mut_pointwise

theorem result : Claim program := by
  refine ⟨⟨[2,1], by simp [allowed]⟩, fun xs _ => ⟨_, _, _, ready xs⟩, ?_⟩
  intro m a xs i k vs order stack dom premises
  obtain ⟨runtime, _, view, room, gathered⟩ := premises
  exact Direct.call (post := sorted xs) (cost := 6) (i := i) (k := k)
    selected (args a xs) rfl rfl (by decide) (by decide) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) runtime view room gathered
    (fun c hm ha => by subst m a; exact sort c xs dom room)

end App
