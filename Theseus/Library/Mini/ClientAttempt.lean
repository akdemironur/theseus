import Theseus.Library.Mini.ClientCatch
import Theseus.Library.Mini.ClientBudget

/-! The reserve calls in the two try blocks are interpreted only
through public method rules. Which exit occurs follows from credits,
with no premise about which internal steps the library takes. -/
noncomputable section
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {c : Views} {g : File} {d : Owners} {q : State} {m : Memory} {x : Item}
  {γ : GName} {p : Program} {k : Code} {w : Word} {Φ : Post} {b : Budget} {R : Assertion}
  {a : Input} {ptr : Saved} {id fn pos arg : String} {test yes err : Expr} {Q : Ensures}

theorem Frame.entered (h : Frame c g d (some ptr) q m) :
    c.v.live d.site q m.enter ∧ c.pv.live q.plan m.enter :=
  ⟨c.v.extend h.valid (fun _ _ _ => rfl) (show m.constantFloor = none from c.v.runtime h.valid),
   c.pv.extend h.plan (fun _ _ _ => rfl) (show m.constantFloor = none from c.v.runtime h.valid)⟩

theorem Valid.request (ok : Valid g a) : Fits a.request := by
  have := ok.fail; unfold limit at this; unfold Fits; omega

theorem attemptRule (ok : Valid g a) (h : Frame c g d (some ptr) q m)
    (call : Invocation γ p fn [.ptr d.site.loc,.num a.request] m.enter (c.loan γ d q b)
      (waiting id test yes err k) [] Q)
    (next : ∀ e out ev, heap γ out ∗ Q e out ev ∗ R ⊢
      wp p (resume (waiting id test yes err k) [] e out) (w ++ ev) Φ) :
    heap γ m ∗ c.loan γ d q b ∗ R ⊢
      wp p (.live (.exec (attempt (modify g.vector fn pos (lit arg a.request)) id test yes err)
        :: k) [] m) w Φ := by
  let ins := Expr.call (value .void pos) fn [mutable g.vector pos,lit arg a.request]
  refine To.wp (t := .live (.eval ins :: waiting id test yes err k) [] m.enter) ?_ ?_
  · refine To.step (u := .live (.exec (.block [modify g.vector fn pos (lit arg a.request),
      .ret (some yes)]) :: .handler (Catch.arm id (checks test err)) [] :: k) [] m) rfl rfl ?_
    exact Arguments.block.trans (Segment.one rfl rfl)
  have receiver : Eval p (mutable g.vector pos) m.enter (.ptr d.site.loc) m.enter :=
    Object.addressOf (Eval.var (h.names ok).1) (c.v.address h.entered.1)
  refine BIBase.Entails.trans ?_ (call.unary (i := value .void pos) receiver
    (literal (s := arg) ok.request) w Φ R next)
  iintro ⟨W,V,F⟩
  ihave W := heap.transport (γ := γ) (m := m) (out := m.enter) (fun _ _ e => e)
    (show m.constantFloor = none from c.v.runtime h.valid) $$ W
  iframe

theorem copyAttemptRule (spec : Spec p c) (ok : Valid g a)
    (h : Frame c g d (some ptr) q m) (pair : Pair a q)
    (eq : ptr.pointer = x.loc) (view : q.Borrow 0 x)
    (ord : Object.Ordinary k) (free : Free k) (room : m.blocks.size + 44 ≤ 2^31)
    (next : ∀ out word, Frame c g d (some ptr) q out → out.blocks.size ≤ m.blocks.size+39 →
      heap γ out ∗ c.loan γ d q a.copied ∗ R ⊢ wp p (.live k [] out) word Φ) :
    heap γ m ∗ c.loan γ d q a.beforeCopy ∗ R ⊢
      wp p (.live (.exec (copyAttempt g a) :: k) [] m) w Φ := by
  have prefixLimit := ok.prefixSize
  have enough : a.beforeCopy.Legal := by simp only [Input.beforeCopy,Budget.Legal,Fits]; omega
  let tail := waiting g.copyCode (copyTest g a) (lit (g.pos 14 12) 1) (lit (g.pos 17 14) 2) k
  have rule := spec.reserve (γ := γ) (k := tail) (vs := []) h.entered.1 h.entered.2 enough
    h.null ok.request ord (fun _ => rfl) (by rw [pair.size]; exact room)
  have gt : (a.request : Int) > q.cap := by have := ok.fail; rw [pair.capacity]; omega
  have le : ¬(a.request : Int) > limit := by have := ok.fail; omega
  have no : ¬ Grow.Enough (a.beforeCopy.spend .allocation) (Grow.count q none) := by
    intro succeeds
    have notEnough : (a.copies : Int) < 0 ∨ (q.size : Int) ≤ a.copies := succeeds.2
    rw [pair.size] at notEnough; omega
  rw [Reserve.post,ite_eq_right le,ite_eq_left gt,Grow.post,
    ite_eq_right (by change (-1 : Int) ≠ 0; decide),ite_eq_right no] at rule
  apply attemptRule (pos := g.pos 13 5) (arg := g.pos 13 15) ok h rule
  intro e out word
  unfold Grow.refusedCopy
  iintro ⟨W,⟨⟨%r,%facts,V,E⟩⟩,F⟩
  obtain ⟨rfl,rfl,_,_,_,paid,refusal,back,_,live,plan⟩ := facts
  obtain ⟨size,cost,code,budget⟩ := copyBill ok paid refusal
  have cap : 2+(16+9*r.partialState.size+r.cost)+5 ≤ 39 := by omega
  have ready := h.handler ok eq (Different.copy ok) back
  rw [code] at ready back
  have run := caught (γ := γ) (R := R) (Φ := Φ) (b := a.copied)
    (yes := lit (g.pos 14 12) 1) (err := lit (g.pos 17 14) 2)
    (test := copyTest g a) (w := w ++ Grow.events (Method.padded m.enter 2) r.partialState.items)
    spec h ord free back live plan (by omega)
    (Observation.copied spec ready view pair ok rfl)
    (fun u h sz => next u _ h (by omega))
  unfold Views.loan at run
  simp only [resume,code,budget]
  iapply run $$ [$W $V $E $F]

theorem moveAttemptRule (spec : Spec p c) (ok : Valid g a)
    (h : Frame c g d (some ptr) q m) (pair : Pair a q)
    (eq : ptr.pointer = x.loc) (view : q.Borrow 0 x) (val : x.value = a.x)
    (ord : Object.Ordinary k) (free : Free k) (room : m.blocks.size + 44 ≤ 2^31)
    (next : ∀ out word, Frame c g d (some ptr) q out → out.blocks.size ≤ m.blocks.size+28 →
      heap γ out ∗ c.loan γ d q a.moved ∗ R ⊢ wp p (.live k [] out) word Φ) :
    heap γ m ∗ c.loan γ d q a.beforeMove ∗ R ⊢
      wp p (.live (.exec (moveAttempt g a) :: k) [] m) w Φ := by
  have prefixLimit := ok.prefixSize
  have enough : a.beforeMove.Legal := by
    simp only [Input.beforeMove,Input.afterCopy,Budget.Legal,Fits]; omega
  let tail := waiting g.moveCode (moveTest g a) (lit (g.pos 24 12) 3) (lit (g.pos 27 14) 4) k
  have rule := spec.move (γ := γ) (k := tail) (vs := []) h.entered.1 h.entered.2 enough
    h.null ok.request ord (fun _ => rfl) (by rw [pair.size]; exact room)
  have gt : ¬(a.request : Int) ≤ q.cap := by have := ok.fail; rw [pair.capacity]; omega
  have le : ¬(a.request : Int) > limit := by have := ok.fail; omega
  have enabled : a.beforeMove.allocations ≠ 0 := by simp only [Input.beforeMove]; omega
  have no : ¬Relocate.Enough a.beforeMove q.size := by
    simp only [Relocate.Enough,Input.beforeMove,pair.size]; omega
  rw [Relocate.post,ite_eq_right le,ite_eq_right gt,ite_eq_right enabled,ite_eq_right no] at rule
  apply attemptRule (pos := g.pos 23 5) (arg := g.pos 23 20) ok h rule
  intro e out word
  unfold Relocate.failed
  iintro ⟨W,⟨⟨%u,%facts,V,E⟩⟩,F⟩
  obtain ⟨rfl,rfl,_,size,_,_,back,_,live,plan⟩ := facts
  obtain ⟨sz,budget⟩ := moveBill ok size
  have ready := h.handler ok eq (Different.move ok) back
  rw [← size] at back
  have run := caught (γ := γ) (R := R) (Φ := Φ) (b := a.moved)
    (yes := lit (g.pos 24 12) 3) (err := lit (g.pos 27 14) 4)
    (test := moveTest g a) (w := w ++ ((Relocate.tempSite m.enter).entry :: releases u.items))
    spec h ord free back live plan (by omega)
    (Observation.moved spec ready view val ok rfl)
    (fun out frame frontier => next out _ frame (by omega))
  unfold Views.loan at run
  simp only [resume,← size,budget]
  iapply run $$ [$W $V $E $F]

end Theseus.Library.Mini.Caller
