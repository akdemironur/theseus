import Theseus.Applications.CircularAccumulate

/-! At every visit the unprocessed suffix decreases by one. The arithmetic
    predicate accounts for every intermediate multiplication and addition. -/
noncomputable section
namespace Theseus.Applications.Circular.Loops
open Logic Logic.Indexed Iris Iris.BI Framework Framework.Borrowed Framework.Dialogue Library Library.Ring
local bi (IProp CppGF)

open Library.Ring.Client (iterTest iterRead iterAdvance readAt compareEnd moveNext)

def condition (f : Scan) :=
  iterTest (f.left) (f.testOp) (f.right) f.it f.o
def forward (f : Scan) := iterAdvance (f.stepOp) (f.stepArg) f.it
def checkNext (f : Scan) (k : Code) :=
  loopTest (condition f) (body f) (forward f) ++ k
def repeatBody (f : Scan) (k : Code) :=
  Instr.again (condition f) (body f) (forward f) :: k

inductive Sum : Int → Int → List Int → Int → Int → Prop where
  | nil : Sum w z [] w z
  | cons : Fits (w*x) → Fits (z+w*x) → Fits (w+1) →
      Sum (w+1) (z+w*x) xs last answer → Sum w z (x :: xs) last answer

structure Names (f : Scan) (n a b : Nat) (it : IteratorResult) (m : Memory) : Prop where
  iterator : m.lookup f.it = .ok (.loc it.site.loc)
  ring : m.lookup f.o = .ok (.loc (fresh f.u f.o n).site.loc)
  weight : m.lookup f.w = .ok (.loc ⟨a,0⟩)
  result : m.lookup f.z = .ok (.loc ⟨b,0⟩)

variable {f : Scan} {p : Program} {V : View} {A : Attachment} {I : IteratorView} {L : IteratorLifetime I}
  {m out : Memory} {n a b j cost : Nat} {it : IteratorResult} {W : Nat → Prop}
  {k : Code} {γ : GName} {hist : Logic.Word} {Φ : Post} {R : Assertion}
  {xs ys : List Int} {w z last answer : Int}

theorem Names.after (h : Names f n a b it m) (step : Changes m out cost W) :
    Names f n a b it out := by
  constructor <;> simp only [Memory.lookup,step.scopes]
  · exact h.iterator
  · exact h.ring
  · exact h.weight
  · exact h.result

theorem visitAll (api : Iterators p V I L) (recover : Recover V A)
    (method : isMethod p unequalName = true) (f : Scan) (phase : Object.Ordinary k)
    (names : Names f n a b it m) (held : A.held (fresh f.u f.o n) m)
    (live : V.live (fresh f.u f.o n).site n m) (tracked : L.held it m)
    (valid : j ≤ xs.length) (remaining : xs.drop j = ys)
    (ok : Sum w z ys last answer) (room : m.blocks.size + (21*ys.length + 10) ≤ 2^31)
    (next : ∀ final h, Changes m final (21*ys.length + 10) (fun _ => True) →
      iprop(heap γ final ∗ V.own (fresh f.u f.o n).site n γ xs ∗ I.own it.site γ (fresh f.u f.o n).site.loc xs.length ∗
        registers γ a b last answer ∗ R ⊢ wp p (.live k [] final) h Φ)) :
    heap γ m ∗ V.own (fresh f.u f.o n).site n γ xs ∗ I.own it.site γ (fresh f.u f.o n).site.loc j ∗
      registers γ a b w z ∗ R ⊢ wp p (.live (checkNext f k) [] m) hist Φ := by
  let choice := Instr.choose (condition f).info (loopBody (condition f) (body f) (forward f)) [] :: k
  have phase' : Object.Ordinary choice := fun _ _ => phase _ _
  induction ok generalizing m j hist with
  | nil =>
    have endIndex : j = xs.length := by
      have len := congrArg List.length remaining
      simp at len
      omega
    subst j
    refine compareEnd (k := choice) api method live tracked names.iterator names.ring phase'
      (by omega) (f.left) (f.testOp) (f.right) ?_
    have stop : To p (.live choice [boolean (xs.length != xs.length)] (Method.padded m 10))
        (.live k [] (Method.padded m 10)) := by simp; exact Segment.one rfl rfl
    exact stop.wp (next _ hist (Changes.holes m 10 _))
  | @cons w x z ys last answer fit sum more _ ih =>
    have current : xs[j]? = some x := by
      have h := congrArg (fun v => v[0]?) remaining
      simpa [List.getElem?_drop] using h
    have lt := (List.getElem?_eq_some_iff.mp current).choose
    have suffix : xs.drop (j+1) = ys := by
      rw [← List.drop_drop,remaining]
      rfl
    refine compareEnd (k := choice) api method live tracked names.iterator names.ring phase'
      (by omega) (f.left) (f.testOp) (f.right) ?_
    let start := Method.padded m 10
    have tested : Changes m start 10 (fun _ => True) := Changes.holes _ _ _
    have take : To p (.live choice [boolean (j != xs.length)] start)
        (.live (.exec (body f) :: repeatBody f k) [] start) := by
      rw [bne_iff_ne.mpr (Nat.ne_of_lt lt)]
      exact Segment.one rfl rfl
    apply take.wp
    have now := names.after tested
    have live' := recover (A.changed held tested) (tested.range (V.range live))
      (V.capacity live).1 (V.capacity live).2
    have used := tested.size
    simp only [List.length_cons] at room
    refine accumulateTerm (m := start) (k := repeatBody f k) api.toIteratorOps f live' (L.changed tracked tested)
      now.iterator current now.weight now.result fit sum more (fun _ _ => phase _ _) (by omega) ?_
    intro mid step
    have soFar := tested.trans step
    have before := soFar.size
    have active := recover (A.changed held soFar) (soFar.range (V.range live))
      (V.capacity live).1 (V.capacity live).2
    have advance : To p (.live (repeatBody f k) [] mid)
        (.live (.exec (forward f) :: checkNext f k) [] mid) := Segment.one rfl rfl
    apply advance.wp
    refine moveNext (k := checkNext f k) api.toIteratorOps active
      (L.live (L.changed tracked soFar) (V.range active).runtime) (names.after soFar).iterator
      lt (fun _ _ => phase _ _) (by omega) (f.stepOp) (f.stepArg) ?_
    intro after moved
    have change := soFar.trans (moved.widen (fun _ _ => trivial))
    have spent := change.size
    have held' := A.changed held change
    have newLive := recover held' (change.range (V.range live)) (V.capacity live).1 (V.capacity live).2
    refine ih (names.after change) held' newLive (L.changed tracked change)
      (by omega) suffix (by omega) ?_
    intro final h rest
    apply next final h
    have bill := change.trans rest
    rw [show 21 * (x :: ys).length + 10 = 10+10+1+(21*ys.length+10) by simp; omega]
    exact bill

end Theseus.Applications.Circular.Loops
