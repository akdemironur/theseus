import Theseus.Applications.CircularIndex

/-! Invoke the selected lvalue overload. After the call the argument
    ticket is returned at the original address for the increment. -/
noncomputable section
namespace Theseus.Applications.Circular.Loops
open Logic Logic.Indexed Iris Iris.BI Framework Framework.Borrowed Framework.Dialogue Library Library.Ring
open Library.Ring.Client (append)
local bi (IProp CppGF)

def head (f : Counter) (tail : List Stmt) :=
  loopTest (guardExpr f) (insertion f) (increase f) ++ .leave :: code tail

def again (f : Counter) (tail : List Stmt) :=
  Instr.again (guardExpr f) (insertion f) (increase f) :: .leave :: code tail

variable {p : Program} {V : View} {A : Attachment} {m : Memory}
  {n j : Nat} {γ : GName} {x : Int} {xs : List Int}

theorem enter (f : Counter) (upper : Fits f.hi) {b : Block} (h : Filling f n j m)
    (slot : Indexed.Slot m ⟨j,0⟩ b 0 .int .live (.num x)) (le : x ≤ f.hi)
    (tail : List Stmt) :
    To p (.live (head f tail) [] m)
      (.live (.eval (insertCall f) :: .drop :: .leave :: again f tail) [] m.enter) := by
  have run := test (p := p) f upper h.name slot
  rw [ite_eq_left le] at run
  let body := Instr.exec (insertion f) :: again f tail
  let choice := Instr.choose (guardExpr f).info
    (loopBody (guardExpr f) (insertion f) (increase f)) [] :: .leave :: code tail
  have select : To p (.live choice [.num 1] m) (.live body [] m) := Segment.one rfl rfl
  refine (run choice []).trans (select.trans ?_)
  exact Arguments.block.trans (Segment.one rfl rfl)

theorem backEdge (f : Counter) {b : Block} (h : Filling f n j m)
    (slot : Indexed.Slot m ⟨j,0⟩ b 0 .int .live (.num x)) (fits : Fits (x+1))
    (tail : List Stmt) :
    To p (.live (again f tail) [] m)
      (.live (head f tail) [] (put m ⟨j,0⟩ b (.num (x+1)))) :=
  To.step (u := .live (.exec (increase f) :: head f tail) [] m) rfl rfl
    (inc (f.inc) (f.idx) h.name slot fits _ _)

theorem iteration (api : Operations p V) (recover : Recover V A) (f : Counter) (upper : Fits f.hi)
    (tail : List Stmt) (hist : Logic.Word) (Φ : Post)
    (h : Filling f n j m) (live : V.live (fresh f.u f.o n).site n m) (held : A.held (fresh f.u f.o n) m)
    (le : x ≤ f.hi) (fits : Fits (x+1)) (room : m.blocks.size + pushCost n xs ≤ 2^31)
    (next : ∀ out ev, Filling f n j out → V.live (fresh f.u f.o n).site n out → A.held (fresh f.u f.o n) out →
      out.blocks.size = m.blocks.size + pushCost n xs →
      iprop(heap γ out ∗ carried f V γ n j (Model.window n xs x) (x+1) ⊢
        wp p (.live (head f tail) [] out) ev Φ)) :
    heap γ m ∗ carried f V γ n j xs x ⊢ wp p (.live (head f tail) [] m) hist Φ := by
  let k := Instr.drop :: .leave :: again f tail
  have ordinaryCall : Object.Ordinary k := fun _ _ => ordinary tail _ _
  have inner : V.live (fresh f.u f.o n).site n m.enter :=
    V.extend live (fun _ _ => rfl) (V.range live).runtime
  have call := append (γ := γ) (x := x) (g := 0) (vs := []) (id := f.o) (source := f.t)
    api inner h.ring h.name h.outside ordinaryCall xs room (f.op) (f.arg)
  have lift : heap γ m ⊢ heap γ m.enter :=
    heap.transport (fun _ _ hb => hb) (V.range live).runtime
  unfold carried
  iintro ⟨H,B,I,O,D⟩
  ihave %fact := Indexed.agreement $$ [$H $I]
  obtain ⟨b,slot⟩ := fact
  ihave H := lift $$ H
  iapply (enter f upper h slot le tail).wp (call hist Φ iprop(owner γ 1 .auto .int n ∗ owner γ j .auto .int 1) ?_) $$ [$H $B $I $O $D]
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
  iapply (continueLoop.trans (backEdge f (h.after change) cell fits tail)).wp wp_update
  imod Indexed.write (w := .num (x+1)) cell trivial $$ [$H $I] with ⟨H,I⟩
  imodintro
  simp only [List.append_nil,after] at last ⊢
  iapply last $$ [$H $B $I $O $D]

end Theseus.Applications.Circular.Loops
