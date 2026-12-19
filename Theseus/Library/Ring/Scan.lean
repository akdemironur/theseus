import Theseus.Library.Ring.WeightedIteratorExit

/-! Open visit-only loop. Unlike the weighted client, this reads
and returns each current cell without evaluating an arithmetic fold.
All statements run under the actual machine with an arbitrary stack. -/
noncomputable section
namespace Theseus.Library.Ring.Client.Scan
open Logic Logic.Indexed Iris Iris.BI Weighted
local bi (IProp CppGF)

def readCell (f : String) := iterRead (loc f 10 24) (loc f 10 25) "d21"
def item (f : String) := Stmt.eval (readCell f)
def testCode (f : String) (k : Code) := loopTest (condition f) (item f) (forward f) ++ k
def scan (f : String) :=
  Stmt.block [IteratorResult.declaration "d21" (loc f 9 18) "d17",
    .loop (condition f) (item f) (forward f) true]

variable {p : Program} {V : View} {A : Attachment} {I : IteratorView} {L : IteratorLifetime I}
  {m : Memory} {n j : Nat} {it : IteratorResult} {k : Code} {vs : Stack} {γ : GName}
  {hist : Logic.Word} {Φ : Post} {R : Assertion} {xs ys : List Int}

theorem visit (api : Iterators p V I L) (recover : Recover V A)
    (method : isMethod p unequalName = true) (f : String) (phase : Object.Ordinary k)
    (name : m.lookup "d21" = .ok (.loc it.site.loc))
    (ring : m.lookup "d17" = .ok (.loc (fresh n).site.loc))
    (held : A.held (fresh n) m) (live : V.live (fresh n).site n m) (tracked : L.held it m)
    (valid : j ≤ xs.length) (remaining : xs.drop j = ys)
    (room : m.blocks.size + (21*ys.length + 10) ≤ 2^31)
    (next : ∀ final h, Changes m final (21*ys.length + 10) (fun _ => True) →
      iprop(heap γ final ∗ V.own (fresh n).site n γ xs ∗ I.own it.site γ (fresh n).site.loc xs.length ∗
        R ⊢ wp p (.live k vs final) h Φ)) :
    heap γ m ∗ V.own (fresh n).site n γ xs ∗ I.own it.site γ (fresh n).site.loc j ∗
      R ⊢ wp p (.live (testCode f k) vs m) hist Φ := by
  let choice := Instr.choose (condition f).info (loopBody (condition f) (item f) (forward f)) [] :: k
  have phase' : Object.Ordinary choice := fun _ _ => phase _ _
  induction ys generalizing m j hist with
  | nil =>
    have endIndex : j = xs.length := by
      have len := congrArg List.length remaining
      simp at len
      omega
    subst j
    refine compareEnd (k := choice) api method live tracked name ring phase'
      (by omega) (loc f 9 35) (loc f 9 38) (loc f 9 41) ?_
    have stop : To p (.live choice (boolean (xs.length != xs.length) :: vs) (Method.padded m 10))
        (.live k vs (Method.padded m 10)) := by simp; exact Segment.one rfl rfl
    exact stop.wp (next _ hist (Changes.holes m 10 _))
  | cons x ys ih =>
    have current : xs[j]? = some x := by
      have h := congrArg (fun v => v[0]?) remaining
      simpa [List.getElem?_drop] using h
    have lt := (List.getElem?_eq_some_iff.mp current).choose
    have suffix : xs.drop (j+1) = ys := by rw [← List.drop_drop,remaining]; rfl
    refine compareEnd (k := choice) api method live tracked name ring phase'
      (by omega) (loc f 9 35) (loc f 9 38) (loc f 9 41) ?_
    let start := Method.padded m 10
    let back := Instr.again (condition f) (item f) (forward f) :: k
    have tested : Changes m start 10 (fun _ => True) := Changes.holes _ _ _
    have take : To p (.live choice (boolean (j != xs.length) :: vs) start)
        (.live (.eval (readCell f) :: .drop :: back) vs start) := by
      rw [bne_iff_ne.mpr (Nat.ne_of_lt lt)]
      exact To.step (u := .live (.exec (item f) :: back) vs start) rfl rfl (Segment.one rfl rfl)
    apply take.wp
    have ready := recover (A.changed held tested) (tested.range (V.range live))
      (V.capacity live).1 (V.capacity live).2
    have used := tested.size
    simp only [List.length_cons] at room
    refine readAt (m := start) (k := .drop :: back) api.toIteratorOps ready
      (L.live (L.changed tracked tested) (V.range ready).runtime) name current
      (fun _ _ => phase _ _) (by omega) (loc f 10 24) (loc f 10 25) ?_
    intro mid step
    have soFar := tested.trans (step.widen (fun _ h => h.elim))
    have before := soFar.size
    have active := recover (A.changed held soFar) (soFar.range (V.range live))
      (V.capacity live).1 (V.capacity live).2
    have advance : To p (.live (.drop :: back) (.num x :: vs) mid)
        (.live (.exec (forward f) :: testCode f k) vs mid) :=
      To.step (u := .live back vs mid) rfl rfl (Segment.one rfl rfl)
    apply advance.wp
    have name' : mid.lookup "d21" = .ok (.loc it.site.loc) := by
      simpa only [Memory.lookup,soFar.scopes] using name
    refine moveNext (k := testCode f k) api.toIteratorOps active
      (L.live (L.changed tracked soFar) (V.range active).runtime) name' lt
      (fun _ _ => phase _ _) (by omega) (loc f 9 56) (loc f 9 58) ?_
    intro after moved
    have change := soFar.trans (moved.widen (fun _ _ => trivial))
    have spent := change.size
    have held' := A.changed held change
    have newLive := recover held' (change.range (V.range live)) (V.capacity live).1 (V.capacity live).2
    refine ih (by simpa only [Memory.lookup,change.scopes] using name)
      (by simpa only [Memory.lookup,change.scopes] using ring) held' newLive
      (L.changed tracked change) (by omega) suffix (by omega) ?_
    intro final h rest
    apply next final h
    rw [show 21 * (x :: ys).length + 10 = 10+10+1+(21*ys.length+10) by simp; omega]
    exact change.trans rest

theorem execute (api : Iterators p V I L) (recover : Recover V A)
    (method : isMethod p unequalName = true) (f : String) (phase : Object.Ordinary k)
    (held : A.held (fresh n) m) (live : V.live (fresh n).site n m)
    (ring : m.lookup "d17" = .ok (.loc (fresh n).site.loc))
    (room : m.blocks.size + (7+(21*xs.length+10)) ≤ 2^31)
    (next : ∀ final h, Changes m final (7+(21*xs.length+10)) (fun _ => True) →
      iprop(heap γ final ∗ V.own (fresh n).site n γ xs ∗ R ⊢ wp p (.live k vs final) h Φ)) :
    heap γ m ∗ V.own (fresh n).site n γ xs ∗ R ⊢
      wp p (.live (.exec (scan f) :: k) vs m) hist Φ := by
  let it := cursor m
  let loop := Stmt.loop (condition f) (item f) (forward f) true
  let tail := Instr.exec loop :: .leave :: k
  have enter : To p (.live (.exec (scan f) :: k) vs m)
      (.live (.exec (IteratorResult.declaration "d21" (loc f 9 18) "d17") :: tail) vs m.enter) :=
    Arguments.block
  apply enter.wp
  have inner : V.live (fresh n).site n m.enter := V.extend live (fun _ _ => rfl) (V.range live).runtime
  have lift : heap γ m ⊢ heap γ (IteratorResult.named m.blocks {} m.scopes "d21").before :=
    heap.transport (fun _ _ h => h) (V.range live).runtime
  have acquire := api.named m.blocks {} m.scopes "d21" (fresh n).site n xs γ "d17"
    (loc f 9 18) tail vs inner ring (by decide) (fun _ _ => phase _ _)
    (by change m.blocks.size + 7 ≤ 2^31; omega)
  refine BIBase.Entails.trans ?_ (acquire hist Φ R ?_)
  · iintro ⟨H,B,F⟩
    ihave H := lift $$ H
    iframe
  intro e mid ev
  dsimp only [IteratorResult.acquired]
  have index : (IteratorResult.named m.blocks {} m.scopes "d21").dest.index xs.length = 0 := rfl
  rw [index]
  iintro ⟨H,⟨%facts,B,T,D⟩,R⟩
  obtain ⟨rfl,rfl,made,live',track,_⟩ := facts
  have name : mid.lookup "d21" = .ok (.loc it.site.loc) := by
    simp only [Memory.lookup,made.1]; rfl
  have ring' : mid.lookup "d17" = .ok (.loc (fresh n).site.loc) := by
    simp only [Memory.lookup,made.1]; exact ring
  have held' := A.extend held made.2.2.1
  have size : mid.blocks.size = m.blocks.size + 7 := made.2.1
  have launch : To p (.live tail vs mid) (.live (testCode f (.leave :: k)) vs mid) :=
    Segment.one rfl rfl
  have visitAll := visit (γ := γ) (j := 0) (xs := xs) (ys := xs) (hist := hist) (Φ := Φ)
    (k := .leave :: k) (vs := vs) (R := iprop(it.storage γ ∗ R)) api recover method f
    (fun _ _ => phase _ _) name ring' held' live' track (by omega) rfl (by omega)
  simp only [resume,List.append_nil]
  simp only [it,cursor] at visitAll
  iapply launch.wp (visitAll ?_) $$ [$H $B $T $D $R]
  intro out h changed
  have close := Weighted.exit (γ := γ) (parent := (fresh n).site.loc) (j := xs.length)
    (k := k) (vs := vs) (hist := h) (Φ := Φ) (R := iprop(V.own (fresh n).site n γ xs ∗ R))
    api (V.range live).runtime made track changed (fun final bill => next final h bill)
  iintro ⟨H,B,T,D,R⟩
  simp only [cursor] at close
  iapply close $$ [$H $T $D $B $R]

end Theseus.Library.Ring.Client.Scan
