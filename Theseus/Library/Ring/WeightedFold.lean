import Theseus.Library.Ring.WeightedIteratorExit

/-! Full named traversal, from declaration to cleanup, with an
arbitrary sequence and initial registers. -/
noncomputable section
namespace Theseus.Library.Ring.Client.Weighted
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def update (state : Int × Int) (x : Int) :=
  (state.1 + 1,state.2 + state.1*x)

variable {p : Program} {V : View} {A : Attachment} {I : IteratorView} {L : IteratorLifetime I}
  {m out : Memory} {n a b : Nat} {k : Code} {γ : GName} {hist : Logic.Word}
  {Φ : Post} {R : Assertion} {xs : List Int} {w z last answer : Int}

theorem Sum.fold (h : Sum w z xs last answer) : xs.foldl update (w,z) = (last,answer) := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => exact ih

theorem sumWindow : Sum 1 0 [3,4,5,6] 5 50 := by
  repeat first | apply Sum.cons | exact Sum.nil | unfold Fits; omega

theorem namesAfter (made : installed m out)
    (ring : m.lookup "d17" = .ok (.loc (fresh n).site.loc))
    (weight : m.lookup "d19" = .ok (.loc ⟨a,0⟩)) (result : m.lookup "d20" = .ok (.loc ⟨b,0⟩)) :
    Names n a b (cursor m) out := by
  constructor <;> simp only [Memory.lookup,made.1]
  · rfl
  · exact ring
  · exact weight
  · exact result

theorem foldAll (api : Iterators p V I L) (recover : Recover V A)
    (method : isMethod p unequalName = true) (f : String) (phase : Object.Ordinary k)
    (held : A.held (fresh n) m) (live : V.live (fresh n).site n m)
    (ring : m.lookup "d17" = .ok (.loc (fresh n).site.loc))
    (weight : m.lookup "d19" = .ok (.loc ⟨a,0⟩)) (result : m.lookup "d20" = .ok (.loc ⟨b,0⟩))
    (ok : Sum w z xs last answer) (room : m.blocks.size + (7+(21*xs.length+10)) ≤ 2^31)
    (next : ∀ final h, Changes m final (7+(21*xs.length+10)) (fun _ => True) →
      iprop(heap γ final ∗ V.own (fresh n).site n γ xs ∗ registers γ a b last answer ∗ R ⊢
        wp p (.live k [] final) h Φ)) :
    heap γ m ∗ V.own (fresh n).site n γ xs ∗ registers γ a b w z ∗ R ⊢
      wp p (.live (.exec (traversal f) :: k) [] m) hist Φ := by
  let it := cursor m
  let loop := Stmt.loop (condition f) (body f) (forward f) true
  let tail := Instr.exec loop :: .leave :: k
  have enter : To p (.live (.exec (traversal f) :: k) [] m)
      (.live (.exec (IteratorResult.declaration "d21" (loc f 9 18) "d17") :: tail) [] m.enter) :=
    Arguments.block
  apply enter.wp
  have inner : V.live (fresh n).site n m.enter := V.extend live (fun _ _ => rfl) (V.range live).runtime
  have lift : heap γ m ⊢ heap γ (IteratorResult.named m.blocks {} m.scopes "d21").before := heap.transport (fun _ _ h => h) (V.range live).runtime
  have acquire := api.named m.blocks {} m.scopes "d21" (fresh n).site n xs γ "d17"
    (loc f 9 18) tail [] inner ring (by decide) (fun _ _ => phase _ _)
    (by change m.blocks.size + 7 ≤ 2^31; omega)
  refine BIBase.Entails.trans ?_ (acquire hist Φ (iprop(registers γ a b w z ∗ R)) ?_)
  · iintro ⟨H,B,F⟩
    ihave H := lift $$ H
    iframe
  intro e mid ev
  dsimp only [IteratorResult.acquired]
  have index : (IteratorResult.named m.blocks {} m.scopes "d21").dest.index xs.length = 0 := rfl
  rw [index]
  iintro ⟨H,⟨%facts,B,T,D⟩,W,R⟩
  obtain ⟨rfl,rfl,made,live',track,_⟩ := facts
  have names := namesAfter made ring weight result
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
  have close := exit (vs := []) (γ := γ) (parent := (fresh n).site.loc) (j := xs.length)
    (k := k) (hist := h) (Φ := Φ)
    (R := iprop(V.own (fresh n).site n γ xs ∗ registers γ a b last answer ∗ R))
    api (V.range live).runtime made track changed (fun final bill => next final h bill)
  iintro ⟨H,B,T,W,D,R⟩
  simp only [cursor] at close
  iapply close $$ [$H $T $D $B $W $R]

end Theseus.Library.Ring.Client.Weighted
