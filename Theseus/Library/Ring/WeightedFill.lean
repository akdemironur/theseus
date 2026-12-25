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

/-! Count down the remaining insertions, recovering the caller's
scope when the loop variable is retired. The slot bound accounts
for the more expensive overwrite case on every iteration. -/
theorem complete (api : Operations p V) (recover : Recover V A)
    (f : String) (tail : List Stmt) (hist : Logic.Word) (Φ : Post)
    (h : Filling n j m) (live : V.live (fresh n).site n m) (held : A.held (fresh n) m)
    (r : Nat) (pos : 1 ≤ x) (last : x + r = 7) (room : m.blocks.size + 18*r ≤ 2^31)
    (next : ∀ out ev, Context n out → V.live (fresh n).site n out → A.held (fresh n) out →
      out.blocks.size ≤ m.blocks.size + 18*r →
      iprop(heap γ out ∗ rights V γ n (insertMany n r xs x) ⊢
        wp p (.live (rest tail) [] out) ev Φ)) :
    heap γ m ∗ carried V γ n j xs x ⊢ wp p (.live (head f tail) [] m) hist Φ := by
  induction r generalizing m x xs hist with
  | zero =>
    have stop : x = 7 := by omega
    subst x
    obtain ⟨held',live'⟩ := h.keep recover held live
    have size : (finished n j m).blocks.size = m.blocks.size := Dynamic.released_size _ _
    have done := next _ hist h.close live' held' (by omega)
    unfold rights at done
    have transport : heap γ (Dynamic.released m j) ⊢ heap γ (finished n j m) :=
      heap.transport (fun _ _ hb => hb) rfl
    have retire := Scalar.release (γ := γ) (x := 7) h.index (V.range live).runtime
    unfold ownedInt at retire
    unfold carried
    iintro ⟨H,B,I,O,D⟩
    ihave %fact := Indexed.agreement $$ [$H $I]
    obtain ⟨b,slot⟩ := fact
    have guard := test (p := p) f h.name slot
    rw [ite_eq_right (by decide : ¬ (7:Int) ≤ 6)] at guard
    let choice := Instr.choose (guardExpr f).info
      (loopBody (guardExpr f) (insertion f) (increase f)) [] :: .leave :: rest tail
    have exit : To p (.live (head f tail) [] m) (.live (rest tail) [] (finished n j m)) :=
      (guard choice []).trans (To.step (u := .live (.leave :: rest tail) [] m) rfl rfl h.leave)
    iapply exit.wp wp_update
    imod retire $$ [$H $D $I] with H
    imodintro
    ihave H := transport $$ H
    dsimp only [insertMany] at done
    iapply done $$ [$H $B $O]
  | succ r ih =>
    have maxCost : pushCost n xs ≤ 18 := by unfold pushCost; split <;> decide
    refine iteration api recover f tail hist Φ h live held (by omega)
      (by unfold Fits; omega) (by omega) ?_
    intro mid ev h' live' held' size
    exact ih ev h' live' held' (by omega) (by omega) (by omega)
      (fun out events ctx active attached bound => next out events ctx active attached (by omega))

theorem fill (api : Operations p V) (recover : Recover V A)
    (f : String) (tail : List Stmt) (hist : Logic.Word) (Φ : Post)
    (ctx : Context n m) (live : V.live (fresh n).site n m) (held : A.held (fresh n) m)
    (room : m.blocks.size + 109 ≤ 2^31)
    (next : ∀ out ev, Context n out → V.live (fresh n).site n out → A.held (fresh n) out →
      out.blocks.size ≤ m.blocks.size + 109 →
      iprop(heap γ out ∗ rights V γ n (insertMany n 6 [] 1) ⊢
        wp p (.live (rest tail) [] out) ev Φ)) :
    heap γ m ∗ rights V γ n [] ⊢
      wp p (.live (rest (filling f :: tail)) [] m) hist Φ := by
  let s : Automatic.Site := ⟨"d18",m.blocks,{},m.scopes⟩
  let out := s.install (s.liveInt 1)
  have bound : 8 < m.blocks.size := A.bound held
  have nz : s.blocks.size ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (by decide) bound)
  have prior : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]? := s.installed_prior _
  have sz : out.blocks.size = m.blocks.size + 1 := by simp [out,Automatic.Site.install,s]
  have rt : out.constantFloor = none := (V.range live).runtime
  have h : Filling n m.blocks.size out := by
    refine ⟨?_,⟨bound,s.liveInt 1,s.present _,⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl⟩,
      ctx.cover.add sz prior⟩
    simp only [out,Automatic.Site.install,s,ctx.scopes]
    rfl
  have decl := Automatic.Site.declareInt (p := p) (loc := loc f 6 16) (z := 1) nz
    (by change m.blocks.size < 2^31; omega) (by unfold Fits; omega)
  have path : To p (.live (rest (filling f :: tail)) [] m) (.live (head f tail) [] out) :=
    Arguments.block.trans ((decl _ _).trans (Segment.one rfl rfl))
  have issue := Automatic.Site.intIssue (z := 1) (γ := γ) nz (V.range live).runtime
  have enter : heap γ m ⊢ heap γ s.before :=
    heap.transport (fun _ _ hb => hb) (V.range live).runtime
  have loop := complete (xs := []) (x := 1) api recover f tail hist Φ h (V.extend live prior rt)
    (A.extend held prior) 6 (by decide) (by decide) (by omega)
    (fun mid ev h' live' held' size => next mid ev h' live' held' (by omega))
  unfold carried at loop
  simp only [slice,Automatic.Site.addr,s] at issue
  apply path.wp
  refine BIBase.Entails.trans ?_ wp_update
  unfold rights
  iintro ⟨H,B,O⟩
  ihave H := enter $$ H
  imod issue $$ H with ⟨H,D,I,-⟩
  imodintro
  iapply loop $$ [$H $B $I $O $D]

end Theseus.Library.Ring.Client.Weighted
