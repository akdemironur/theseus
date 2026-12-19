import Theseus.Logic.CountedSteps
import Theseus.Logic.ManyInstance

/-! Symbolic verification of the translated bump_many body with an open
bump contract. The body does not inspect the definition of bump. -/
namespace Theseus.Logic
namespace ManyProof

def assignment : Source :=
  ⟨"_Z9bump_manyRii","_Z4bumpRi","d1","d2",
    (let l := ("tests/fixtures/logic/bump_many.cpp:" ++ ·)
     ⟨l "4:12",l "4:20",l "5:9",l "5:14",l "6:9",l "6:11",l "8:12"⟩),rfl,by decide,by decide⟩

namespace Caller
variable {p : Program} {d : Source} (f : Caller d) (k : Code) (vs : Stack)

theorem bump (f : Caller assignment) (h : Bump bumpMany) (z r : Int) (fits : Fits z) (room : z < 2147483647) :
    Eval bumpMany assignment.call (f.atLoop z r).enter (.num (z + 1)) (f.atLoop (z+1) r).enter := by
  have live : HasInt (f.atLoop z r).enter f.a (f.cell z) z := by
    have hx := f.live_x z r
    exact ⟨hx.nz, hx.idx, hx.present, hx.ty, hx.size, hx.live, hx.scalar, hx.cells, hx.runtime⟩
  intro k vs
  refine Arguments.call1.trans ?_
  refine (Eval.var (f.lookup_x_inner z r) _ _).trans ?_
  rw [← f.advance_x z r (z+1)]
  exact h _ _ _ _ _ _ _ live fits room

theorem iteration (f : Caller assignment) (h : Bump bumpMany) (z r : Int) (fits : Fits z) (room : z < 2147483647)
    (bounds : 0 < r ∧ r ≤ 2147483647) :
    Exec bumpMany assignment.body (f.atLoop z r) (f.atLoop (z+1) (r-1)) := by
  intro k vs
  refine To.step (u := .live (.exec (.eval assignment.call) :: .exec (.eval assignment.dec) :: .leave :: k)
    vs (f.atLoop z r).enter) rfl rfl ?_
  refine (Exec.discard (f.bump h z r fits room) _ _).trans ?_
  refine (Exec.discard (f.decrease (z+1) r bounds) _ _).trans ?_
  exact To.leave rfl

/-- At the head of the loop the remaining count is a natural number
ranging up to the original by-value argument. -/
def Inv (r : Nat) (m : Memory) : Prop :=
  (r : Int) ≤ f.count ∧ m = f.atLoop (f.n + f.count - r) r

theorem inv_cells {r : Nat} {m : Memory} (inv : f.Inv r m) :
    0 ≤ (r : Int) ∧ (r : Int) ≤ f.count ∧
    HasInt m f.a (f.cell (f.n + f.count - r)) (f.n + f.count - r) ∧
    HasInt m f.c (countBlock r) r ∧ f.a.block ≠ f.c.block := by
  obtain ⟨hr, rfl⟩ := inv
  exact ⟨Int.natCast_nonneg r, hr, f.live_x _ _, f.live_count _ _, Nat.ne_of_lt f.within⟩

theorem preserve (f : Caller assignment) (h : Bump bumpMany) (finish : Fits (f.n + f.count))
    (r : Nat) (m : Memory) (inv : f.Inv (r+1) m) :
    ∃ m', f.Inv r m' ∧ To bumpMany (.live (loopBody assignment.cmp assignment.body .skip ++ k) vs m)
      (.live (loopTest assignment.cmp assignment.body .skip ++ k) vs m') := by
  obtain ⟨hr, rfl⟩ := inv
  let rem : Int := ↑(r+1)
  let z := f.n + f.count - rem
  have lo := f.start.1
  have hi := finish.2
  have limit := f.bound
  have positive : 0 < rem := by omega
  have fits : Fits z := by unfold Fits; omega
  have room : z < 2147483647 := by omega
  refine ⟨f.atLoop (z+1) (rem-1), ⟨by omega, ?_⟩, ?_⟩
  · rw [show z + 1 = f.n + f.count - r by omega, show rem - 1 = (r : Int) by omega]
  · change To bumpMany (.live (.exec assignment.body :: .again assignment.cmp assignment.body .skip :: k) vs (f.atLoop z rem)) _
    refine (f.iteration h z rem fits room ⟨positive, by omega⟩ _ _).trans ?_
    refine To.step (u := .live (.exec .skip :: (loopTest assignment.cmp assignment.body .skip ++ k))
      vs (f.atLoop (z+1) (rem-1))) rfl rfl ?_
    exact Exec.skip _ _

theorem zero_test (m : Memory) (inv : f.Inv 0 m) :
    To p (.live (loopTest d.cmp d.body .skip ++ k) vs m)
      (.live k vs (f.atLoop (f.n + f.count) 0)) := by
  obtain ⟨_, rfl⟩ := inv
  simp only [Int.natCast_zero, Int.sub_zero]
  change To p (.live (.eval d.cmp :: .choose d.cmp.info (loopBody d.cmp d.body .skip) [] :: k)
    vs (f.atLoop (f.n + f.count) 0)) _
  exact (f.test _ _ _ _).trans (To.choose (b := false) rfl)

theorem positive_test (r : Nat) (m : Memory) (inv : f.Inv (r+1) m) :
    To p (.live (loopTest d.cmp d.body .skip ++ k) vs m)
      (.live (loopBody d.cmp d.body .skip ++ k) vs m) := by
  obtain ⟨_, rfl⟩ := inv
  let z := f.n + f.count - (↑(r+1) : Int)
  change To p (.live (.eval d.cmp :: .choose d.cmp.info (loopBody d.cmp d.body .skip) [] :: k)
    vs (f.atLoop z (↑(r+1)))) _
  refine (f.test _ _ _ _).trans ?_
  apply To.choose (b := true)
  simp [boolean, truth]

theorem iterate (f : Caller assignment) (h : Bump bumpMany) (finish : Fits (f.n + f.count)) :
    To bumpMany (.live (.exec assignment.loop :: k) vs (f.atLoop f.n f.count))
      (.live k vs (f.atLoop (f.n + f.count) 0)) := by
  refine To.whileRule (n := f.count.toNat) f.Inv (f.zero_test k vs)
    (f.positive_test k vs) (f.preserve k vs h finish) ?_
  unfold Inv
  simp [Int.toNat_of_nonneg f.nonneg]

end Caller
end ManyProof

/-- The sole functional dependency of this proof is the linked contract
for bump. No bound on the number of machine transitions is used. -/
theorem many_body (h : Bump bumpMany) : Many := by
  intro i order args k vs m a b n count hd hx shape room fits nonneg bound finish
  let f : ManyProof.Caller ManyProof.assignment := ⟨m, a, b, n, count, hx, shape, room, fits, nonneg, bound⟩
  exact (f.enter (p := bumpMany) k vs rfl i order args hd).trans
    ((f.iterate (ManyProof.assignment.after k) vs h finish).trans (f.returnToCaller k vs (n + count)))

end Theseus.Logic
