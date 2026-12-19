import Theseus.Applications.CircularFocus

/-! Automatic array and pointer-pair declaration. The two pointer
    expressions are checked in every permitted argument environment. -/
noncomputable section
namespace Theseus.Applications.Circular
open Logic Logic.Indexed Iris Iris.BI Framework Framework.Borrowed Framework.Dialogue Library Library.Ring
open Library.Ring.Client (var)
local bi (IProp CppGF)

variable {p : Program} {V : View} {A : Attachment} {I : IteratorView} {L : IteratorLifetime I}
  {u o t l q : String} {n j cost budget : Nat} {m out : Memory} {γ : GName}
  {xs ys : List Int} {x answer : Int} {ss : List Stmt} {W : Nat → Prop}

def base (u : String) (n : Nat) (l : String) : Expr :=
  .cast ⟨.ptr .int,.prvalue,l⟩ "ArrayToPointerDecay" (var l u (.array .int n))

theorem decay (ambient : (fresh u o n).Ambient m) (pos : 0 < n) (distinct : u ≠ o) (l : String) :
    Eval p (base u n l) m (.ptr (fresh u o n).base) m := by
  have name : m.lookup u = .ok (.loc (fresh u o n).base) := by
    rw [ambient.lookup u distinct]
    simp [Memory.lookup,fresh,Fresh.before,List.lookup]
    rfl
  have present : m.blocks[(fresh u o n).base.block]? = some (some (Automatic.Site.active n ∅)) :=
    ambient.present _ (by change 1 < 2; decide)
  refine Eval.cast (Eval.var name) (by decide) ?_
  change m.address (.loc (fresh u o n).base) = _
  simp [Memory.address,Memory.element,Memory.storageAt,show (fresh u o n).base.block ≠ 0 from Nat.one_ne_zero,
    present,show (fresh u o n).base.index = 0 by rfl,Automatic.Site.active,pos,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem arguments {l q w z : String} (distinct : u ≠ o) (pos : 0 < n) (size : n ≤ 2^30) :
    (fresh u o n).Arguments p n (base u n l)
      (.binary ⟨.ptr .int,.prvalue,w⟩ "+" (base u n q) (.lit ⟨.int,.prvalue,z⟩ n)) := by
  intro m ambient
  refine ⟨decay ambient pos distinct l,?_⟩
  let a := (fresh u o n).base
  have present : m.blocks[a.block]? = some (some (Automatic.Site.active n ∅)) :=
    ambient.present _ (by change 1 < 2; decide)
  have r : Range m a n :=
    ⟨Nat.one_ne_zero,⟨_,present,rfl,rfl,by change 0+n ≤ n; omega⟩,ambient.runtime⟩
  have literal : Eval p (.lit ⟨.int,.prvalue,z⟩ n) m (.num n) m := by
    rw [← Automatic.Site.literal_int (z) (show Fits (n : Int) by unfold Fits; omega)]
    exact Eval.lit
  have compute : binaryOp m (.ptr .int) "+" (.ptr a) (.num n) = .ok (m,.ptr (advance a n)) := by
    simp [binaryOp,show isAssign "+" = false by rfl,binaryValue,r.one_past,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  let info : Info := ⟨.ptr .int,.prvalue,w⟩
  refine Eval.both (fun _ _ => rfl) (decay ambient pos distinct q) literal ?_ ?_
  · intro k vs
    change [applyBinary info "+" false k (.num n :: .ptr a :: vs) m] = _
    simp [applyBinary,operands,info,compute]; rfl
  · intro k vs
    change [applyBinary info "+" true k (.ptr a :: .num n :: vs) m] = _
    simp [applyBinary,operands,info,compute]; rfl

theorem start {tail : List Stmt} {i : Info} {left right : Expr}
    (api : Spec p V A)
    (entry : initial p = .live [.exec (.block (Automatic.Site.zeros u l n ::
      (fresh u o n).stmt i left right :: tail)),.endCall "main" .int] [] {})
    (record : i.ty = .record ringName)
    (args : (fresh u o n).Arguments p n left right)
    (pos : 0 < n) (size : n ≤ 2^30)
    (next : Run p (focus V A u o n) [] none 12 tail answer) :
    VerifiedMain p (· = answer) (fun _ => False) := by
  intro γ
  rw [entry]
  apply To.wp Arguments.block
  have nz : (site u).blocks.size ≠ 0 := Nat.one_ne_zero
  have init := Automatic.Site.declareZeros (p := p) (loc := l)
    nz (by change 1 < 2^31; decide) (by omega) pos (code ((fresh u o n).stmt i left right :: tail)) []
  apply init.wp
  have enter : heap γ {} ⊢ heap γ (site u).before := heap.transport (fun _ _ h => h) rfl
  refine BIBase.Entails.trans (BIBase.Entails.trans of_scalar enter) ?_
  refine BIBase.Entails.trans ?_ wp_update
  have issue := Automatic.Site.zeroIssue (γ := γ) (n := n) nz rfl
  have run := api.construct (fresh u o n) γ (List.replicate n 0)
    i left right (code tail) [] record
  rw [List.length_replicate] at run
  have rule := run args range direct pos (by omega) (by change 2+10 ≤ 2^31; decide)
  have caller := rule [] (post answer) iprop(owner γ 1 .auto .int n) (fun e m ev => by
    iintro ⟨W,⟨%facts,Q⟩,O⟩
    obtain ⟨rfl,rfl,built,held,live⟩ := facts
    simp only [resume,List.nil_append]
    have base := Base.built built
    have cont := next γ m (fresh u o n).events ⟨held,live,base.receiver⟩ base built.size
    change heap γ m ∗ V.own _ _ γ [] ∗ owner γ 1 .auto .int n ⊢ _ at cont
    iapply cont $$ [$W $Q $O])
  change heap γ (site u).before ⊢ |==> wp p (.live (code ((fresh u o n).stmt i left right :: tail)) []
    (values u n)) [] (post answer)
  change heap γ (fresh u o n).before ∗ slice γ (fresh u o n).base (fresh u o n).gen (List.replicate n 0) ∗
    owner γ 1 .auto .int n ⊢ wp p (.live (code ((fresh u o n).stmt i left right :: tail)) []
      (values u n)) [] (post answer) at caller
  change heap γ (site u).before ⊢ |==> (heap γ (fresh u o n).before ∗
    owner γ 1 .auto .int n ∗ slice γ (fresh u o n).base (fresh u o n).gen (List.replicate n 0)) at issue
  iintro W
  imod issue $$ W with ⟨W,O,X⟩
  imodintro
  iapply caller $$ [$W $X $O]

end Theseus.Applications.Circular
