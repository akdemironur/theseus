import Spec
import Theseus.Framework.DirectCall

namespace App
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable
open Scalar.Witness

theorem ready (xs : List Int) :
    callReady (caller xs) base xs [0,1] (arguments base xs).reverse [] :=
  ⟨rfl, Direct.witness xs, by change 2 + privateSlots ≤ 2^31; decide, rfl⟩

-- The ends have their final values. The open middle still has the entry
-- values. On an odd length the last exchange writes the same index twice.
def invariant (xs ys : List Int) (lo hi : Nat) : Prop :=
  lo + hi = xs.length ∧ ys.length = xs.length ∧
  ∀ j, j < xs.length →
    cell ys j = if j < lo ∨ hi ≤ j then cell xs (xs.length - 1 - j) else cell xs j

def swapEnds (ys : List Int) (lo hi : Nat) :=
  (ys.set lo (cell ys (hi-1))).set (hi-1) (cell ys lo)

variable {xs ys : List Int} {lo hi : Nat}

theorem exchange (inv : invariant xs ys lo hi) (lt : lo < hi) :
    invariant xs (swapEnds ys lo hi) (lo+1) (hi-1) := by
  obtain ⟨sum,len,cells⟩ := inv
  refine ⟨by omega,by simp [swapEnds,len],?_⟩
  intro j hj
  unfold swapEnds
  rw [cell_set (by simp only [List.length_set]; omega), cell_set (by omega)]
  by_cases right : hi - 1 = j
  · rw [ite_eq_left right,cells _ (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    exact congrArg _ (by omega)
  rw [ite_eq_right right]
  by_cases left : lo = j
  · rw [ite_eq_left left,cells _ (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    exact congrArg _ (by omega)
  rw [ite_eq_right left,cells j hj]
  split <;> split <;> first | rfl | omega

theorem finished (inv : invariant xs ys lo hi) (done : hi - lo = 0) :
    ys = xs.reverse := by
  obtain ⟨_,len,cells⟩ := inv
  apply cell_ext (by simp [len])
  intro j hj
  rw [cell_reverse (by omega),cells _ (by omega),ite_eq_left (by omega)]

def selected := cpp_select% (definition program symbol)
def args (a : Addr) (n : Nat) :=
  Scalar.layoutOf selected (fun a n (_ : Unit) => [.ptr a,.int n]) a n ()

def sweep (xs : List Int) : Loop (List Int × Nat × Nat × Int) where
  valid s := invariant xs s.1 s.2.1 s.2.2.1
  slots _ := 5
  locals s := [s.2.2.2,s.2.2.1,s.2.1,xs.length]
  data s := s.1
  rank s := s.2.2.1 - s.2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem reverse (c : Input) (dom : allowed xs) (room : c.caller.blocks.size + 5 ≤ 2^31) :
    let actual := args c.base xs.length
    Direct.Runs program c (Scalar.env actual) actual.length xs [selected.fn.body]
      (Direct.Returns 5 (· = xs.reverse)) := by
  unfold allowed at dom
  have arity : (args c.base xs.length).length = 2 := rfl
  dsimp only
  direct_sweep
  direct_loop (sweep xs) (xs,0,xs.length,0)
  all_goals simp only [sweep]
  · refine ⟨by omega,rfl,?_⟩
    intro j h
    rw [ite_eq_right (by omega)]
  · intro s _
    direct_sweep
  · rintro ⟨ys,lo,hi,tmp⟩ inv active
    have sum := inv.1
    have len := inv.2.1
    dsimp only at *
    have pos : 1 ≤ hi := by omega
    apply Direct.Runs.block
    apply Direct.Runs.decrease
    case hit => rfl
    case ty => rfl
    case old => rfl
    case result => rfl
    case room => unfold Logic.Fits; omega
    rw [predIndex pos]
    direct_sweep
    refine ⟨(swapEnds ys lo hi,lo+1,hi-1,cell ys lo),
      exchange inv (by omega),by dsimp; omega,rfl,rfl,rfl⟩
  · intro s inv done
    direct_sweep
    exact ⟨_,rfl,rfl,finished inv done⟩

theorem result : Claim program := by
  refine ⟨⟨[7,4],by unfold allowed; decide⟩,fun xs _ => ⟨_,_,_,ready xs⟩,?_⟩
  intro m a xs i k vs order stack dom premises
  obtain ⟨runtime,view,room,gathered⟩ := premises
  obtain ⟨out,_,rfl,data,kept,path⟩ :=
    Direct.call (post := (· = xs.reverse)) (cost := 5) (i := i) (k := k)
      selected (args a xs.length) rfl rfl (by decide) (by decide)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      runtime view room gathered (fun c hm ha => by subst m a; exact reverse c dom room)
  exact ⟨out,⟨rfl,data,kept⟩,path⟩

-- Specialize the universal theorem at a continuation with nothing left to do.
def Returns (m : Memory) (a : Addr) (xs ys : List Int) : Prop :=
  ∃ out, intArray out a ys ∧ frame m out a xs.length ∧
    Behavior.MustReach program
      (.live [.invoke ⟨.void,.prvalue,"reverse"⟩ symbol [0,1]] (arguments a xs).reverse m)
      (.live [] [.unit] out) (fun x y => RollbackTrace.observe x y = [])

theorem sample {m : Memory} {a : Addr} (dom : allowed xs)
    (pre : callReady m a xs [0,1] (arguments a xs).reverse []) (eq : xs.reverse = ys) :
    Returns m a xs ys := by
  obtain ⟨_,⟨_,data,kept⟩,path⟩ := result.2.2 _ _ _ ⟨.void,.prvalue,"reverse"⟩ [] _ _ _ dom pre
  exact ⟨_,eq ▸ data,kept,path⟩

example : Returns (caller []) base [] [] ∧
    Returns (caller [2,3,7]) base [2,3,7] [7,3,2] ∧
    Returns (caller [71,7,4,83]) ⟨1,1⟩ [7,4] [4,7] := by
  refine ⟨sample (by unfold allowed; decide) (ready _) rfl,
    sample (by unfold allowed; decide) (ready _) rfl,
    sample (by unfold allowed; decide) ?_ rfl⟩
  refine ⟨rfl,⟨by decide,_,rfl,rfl,rfl,by decide,?_⟩,by decide,rfl⟩
  rintro (_|_|_) x h <;> first | contradiction | cases h; exact ⟨rfl,rfl⟩

end App
