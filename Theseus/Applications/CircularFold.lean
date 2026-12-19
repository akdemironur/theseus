import Theseus.Applications.CircularClose

/-! Start the named cursor and fold over an arbitrary logical order. -/
noncomputable section
namespace Theseus.Applications.Circular.Loops
open Logic Logic.Indexed Iris Iris.BI Framework Framework.Borrowed Framework.Dialogue Library Library.Ring
local bi (IProp CppGF)

open Library.Ring.Client (iterTest iterRead iterAdvance readAt compareEnd moveNext)

def update (state : Int × Int) (x : Int) :=
  (state.1 + 1,state.2 + state.1*x)

variable {f : Scan} {p : Program} {V : View} {A : Attachment} {I : IteratorView} {L : IteratorLifetime I}
  {m out : Memory} {n a b : Nat} {k : Code} {γ : GName} {hist : Logic.Word}
  {Φ : Post} {R : Assertion} {xs : List Int} {w z last answer : Int}

theorem Sum.fold (h : Sum w z xs last answer) : xs.foldl update (w,z) = (last,answer) := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => exact ih

theorem namesAfter (sep : f.OK) (made : installed f m out)
    (ring : m.lookup f.o = .ok (.loc (fresh f.u f.o n).site.loc))
    (weight : m.lookup f.w = .ok (.loc ⟨a,0⟩)) (result : m.lookup f.z = .ok (.loc ⟨b,0⟩)) :
    Names f n a b (cursor f m) out := by
  have keep : ∀ i, i ≠ f.it → out.lookup i = m.lookup i := by
    intro i ne
    simp [Memory.lookup,made.1,IteratorResult.binding,List.lookup,beq_eq_false_iff_ne.mpr ne]
  refine ⟨?_,(keep _ sep.ring).trans ring,(keep _ sep.factor).trans weight,
    (keep _ sep.total).trans result⟩
  simp [Memory.lookup,made.1,IteratorResult.binding,List.lookup]
  rfl

theorem foldAll (api : Iterators p V I L) (recover : Recover V A)
    (method : isMethod p unequalName = true) (f : Scan) (sep : f.OK) (phase : Object.Ordinary k)
    (held : A.held (fresh f.u f.o n) m) (live : V.live (fresh f.u f.o n).site n m)
    (ring : m.lookup f.o = .ok (.loc (fresh f.u f.o n).site.loc))
    (weight : m.lookup f.w = .ok (.loc ⟨a,0⟩)) (result : m.lookup f.z = .ok (.loc ⟨b,0⟩))
    (ok : Sum w z xs last answer) (room : m.blocks.size + (7+(21*xs.length+10)) ≤ 2^31)
    (next : ∀ final h, Changes m final (7+(21*xs.length+10)) (fun _ => True) →
      iprop(heap γ final ∗ V.own (fresh f.u f.o n).site n γ xs ∗ registers γ a b last answer ∗ R ⊢
        wp p (.live k [] final) h Φ)) :
    heap γ m ∗ V.own (fresh f.u f.o n).site n γ xs ∗ registers γ a b w z ∗ R ⊢
      wp p (.live (.exec (traversal f) :: k) [] m) hist Φ := by
  let it := cursor f m
  let loop := Stmt.loop (condition f) (body f) (forward f) true
  let tail := Instr.exec loop :: .leave :: k
  have enter : To p (.live (.exec (traversal f) :: k) [] m)
      (.live (.exec (IteratorResult.declaration f.it (f.beginPos) f.o) :: tail) [] m.enter) :=
    Arguments.block
  apply enter.wp
  have inner : V.live (fresh f.u f.o n).site n m.enter := V.extend live (fun _ _ => rfl) (V.range live).runtime
  have lift : heap γ m ⊢ heap γ (IteratorResult.named m.blocks {} m.scopes f.it).before := heap.transport (fun _ _ h => h) (V.range live).runtime
  have acquire := api.named m.blocks {} m.scopes f.it (fresh f.u f.o n).site n xs γ f.o
    (f.beginPos) tail [] inner ring sep.ring (fun _ _ => phase _ _)
    (by change m.blocks.size + 7 ≤ 2^31; omega)
  refine BIBase.Entails.trans ?_ (acquire hist Φ (iprop(registers γ a b w z ∗ R)) ?_)
  · iintro ⟨H,B,F⟩
    ihave H := lift $$ H
    iframe
  intro e mid ev
  dsimp only [IteratorResult.acquired]
  have index : (IteratorResult.named m.blocks {} m.scopes f.it).dest.index xs.length = 0 := rfl
  rw [index]
  iintro ⟨H,⟨%facts,B,T,D⟩,W,R⟩
  obtain ⟨rfl,rfl,made,live',track,_⟩ := facts
  have names := namesAfter sep made ring weight result
  have held' := A.extend held made.2.2.1
  have size : mid.blocks.size = m.blocks.size + 7 := made.2.1
  have launch : To p (.live tail [] mid) (.live (checkNext f (.leave :: k)) [] mid) :=
    Segment.one rfl rfl
  have visit := visitAll (γ := γ) (j := 0) (xs := xs) (ys := xs) (hist := hist) (Φ := Φ)
    (k := .leave :: k) (R := iprop(it.storage γ ∗ R)) api recover method f
    (fun _ _ => phase _ _) names held' live' track (by omega) rfl ok (by omega)
  simp only [resume,List.append_nil]
  simp only [it,cursor] at visit
  iapply launch.wp (visit ?_) $$ [$H $B $T $W $D $R]
  intro out h changed
  have close := exit (f := f) (vs := []) (γ := γ) (parent := (fresh f.u f.o n).site.loc) (j := xs.length)
    (k := k) (hist := h) (Φ := Φ)
    (R := iprop(V.own (fresh f.u f.o n).site n γ xs ∗ registers γ a b last answer ∗ R))
    api (V.range live).runtime made track changed (fun final bill => next final h bill)
  iintro ⟨H,B,T,W,D,R⟩
  simp only [cursor] at close
  iapply close $$ [$H $T $D $B $W $R]

end Theseus.Applications.Circular.Loops
