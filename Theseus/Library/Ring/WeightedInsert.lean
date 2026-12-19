import Theseus.Library.Ring.WeightedContext

/-! One iteration of the lvalue insertion loop. The public overload
returns the argument ticket at the same address. Increment writes
through that ticket only after the body block has ended. -/
noncomputable section
namespace Theseus.Library.Ring.Client.Weighted
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def head (f : String) (tail : List Stmt) :=
  loopTest (guardExpr f) (insertion f) (increase f) ++ .leave :: rest tail

def again (f : String) (tail : List Stmt) :=
  Instr.again (guardExpr f) (insertion f) (increase f) :: .leave :: rest tail

variable {p : Program} {V : View} {A : Attachment} {m : Memory}
  {n j : Nat} {γ : GName} {x : Int} {xs : List Int}

theorem enter {b : Block} (h : Filling n j m)
    (slot : Slot m ⟨j,0⟩ b 0 .int .live (.num x)) (le : x ≤ 6)
    (f : String) (tail : List Stmt) :
    To p (.live (head f tail) [] m)
      (.live (.eval (insertCall f) :: .drop :: .leave :: again f tail) [] m.enter) := by
  have run := test (p := p) f h.name slot
  rw [ite_eq_left le] at run
  let body := Instr.exec (insertion f) :: again f tail
  let choice := Instr.choose (guardExpr f).info
    (loopBody (guardExpr f) (insertion f) (increase f)) [] :: .leave :: rest tail
  have select : To p (.live choice [.num 1] m) (.live body [] m) := Segment.one rfl rfl
  refine (run choice []).trans (select.trans ?_)
  exact Arguments.block.trans (Segment.one rfl rfl)

theorem backEdge {b : Block} (h : Filling n j m)
    (slot : Slot m ⟨j,0⟩ b 0 .int .live (.num x)) (fits : Fits (x+1))
    (f : String) (tail : List Stmt) :
    To p (.live (again f tail) [] m)
      (.live (head f tail) [] (put m ⟨j,0⟩ b (.num (x+1)))) :=
  To.step (u := .live (.exec (increase f) :: head f tail) [] m) rfl rfl
    (inc (loc f 6 27) (loc f 6 29) h.name slot fits _ _)

theorem iteration (api : Operations p V) (recover : Recover V A) (f : String)
    (tail : List Stmt) (hist : Logic.Word) (Φ : Post)
    (h : Filling n j m) (live : V.live (fresh n).site n m) (held : A.held (fresh n) m)
    (le : x ≤ 6) (fits : Fits (x+1)) (room : m.blocks.size + pushCost n xs ≤ 2^31)
    (next : ∀ out ev, Filling n j out → V.live (fresh n).site n out → A.held (fresh n) out →
      out.blocks.size = m.blocks.size + pushCost n xs →
      iprop(heap γ out ∗ carried V γ n j (Model.window n xs x) (x+1) ⊢
        wp p (.live (head f tail) [] out) ev Φ)) :
    heap γ m ∗ carried V γ n j xs x ⊢ wp p (.live (head f tail) [] m) hist Φ := by
  let k := Instr.drop :: .leave :: again f tail
  have ordinaryCall : Object.Ordinary k := fun _ _ => ordinary tail _ _
  have inner : V.live (fresh n).site n m.enter :=
    V.extend live (fun _ _ => rfl) (V.range live).runtime
  have call := append (γ := γ) (x := x) (g := 0) (vs := []) (id := "d17") (source := "d18")
    api inner h.ring h.name h.outside ordinaryCall xs room (loc f 6 32) (loc f 6 50)
  have lift : heap γ m ⊢ heap γ m.enter :=
    heap.transport (fun _ _ hb => hb) (V.range live).runtime
  unfold carried
  iintro ⟨H,B,I,O,D⟩
  ihave %fact := Indexed.agreement $$ [$H $I]
  obtain ⟨b,slot⟩ := fact
  ihave H := lift $$ H
  iapply (enter h slot le f tail).wp (call hist Φ iprop(owner γ 1 .auto .int n ∗ owner γ j .auto .int 1) ?_) $$ [$H $B $I $O $D]
  intro e mid ev
  dsimp only [View.afterPush]
  iintro ⟨H,⟨%facts,B,I⟩,O,D⟩
  obtain ⟨rfl,rfl,live',step⟩ := facts
  let after := restoreScope m mid
  have change := scopesRestored step
  have continueLoop : To p (.live k [.unit] mid) (.live (again f tail) [] after) :=
    To.step (u := .live (.leave :: again f tail) [] mid) rfl rfl (closeBody step)
  have convert : heap γ mid ⊢ heap γ after :=
    heap.transport (fun _ _ hb => hb) (V.range live).runtime
  dsimp only [resume]
  ihave H := convert $$ H
  ihave %returned := Indexed.agreement $$ [$H $I]
  obtain ⟨c,cell⟩ := returned
  have written := Changes.write (W := fun _ => True) cell (.num (x+1)) trivial
  have all := (change.widen (V := fun _ => True) (fun _ _ => trivial)).trans written
  have held' := A.changed held all
  have active := recover held' (all.range (V.range live)) (V.capacity live).1 (V.capacity live).2
  have last := next _ (hist ++ pushEvents m.enter n xs) (h.after all) active held' all.size
  unfold carried at last
  iapply (continueLoop.trans (backEdge (h.after change) cell fits f tail)).wp wp_update
  imod Indexed.write (w := .num (x+1)) cell trivial $$ [$H $I] with ⟨H,I⟩
  imodintro
  simp only [List.append_nil,after] at last ⊢
  iapply last $$ [$H $B $I $O $D]

end Theseus.Library.Ring.Client.Weighted
