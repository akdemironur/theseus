import Theseus.Library.Search.ClientCleanup

/-! Return conversion and cleanup for a call in a return statement.
The search result is small enough to be represented exactly as an int. -/
noncomputable section
namespace Theseus.Library.Search.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {γ : GName} {a : Input} {f : File} {n : Nat}

def afterCall (f : File) : Code :=
  [.cast ⟨.int,.prvalue,f.call⟩ "IntegralCast",
   .cast ⟨.int,.prvalue,f.conversion⟩ "NoOp",.jump .ret,.leave,.endCall "main" .int]

theorem prepare : To p (.live (returnCode f a) [] (ready f a))
    (.live (.eval (call f a) :: afterCall f) [] (ready f a)) := by
  let cast := Expr.cast ⟨.int,.prvalue,f.call⟩ "IntegralCast" (call f a)
  let whole := Expr.cast ⟨.int,.prvalue,f.conversion⟩ "NoOp" cast
  let k := [Instr.jump .ret,.leave,.endCall "main" .int]
  refine To.step (u := .live (.eval whole :: k) [] (ready f a)) rfl rfl ?_
  refine To.step (u := .live (.eval cast :: .cast ⟨.int,.prvalue,f.conversion⟩ "NoOp" :: k)
    [] (ready f a)) rfl rfl ?_
  exact Segment.one rfl rfl

def cleanupCodeFor (f : File) (a : Input) : Code :=
  .destroy "" (.loc (descriptor f a).loc) :: .expire :: exit

theorem convert (ok : Conditions f a) :
    To p (.live (afterCall f) [.num a.answer] (returned f a n))
      (.live (cleanupCodeFor f a) [.num a.answer] (returned f a n)) := by
  let m := returned f a n
  let k := [Instr.jump .ret,.leave,.endCall "main" .int]
  let i := Info.mk .int .prvalue f.call
  let l := Info.mk .int .prvalue f.conversion
  have integer : castValue m .int "IntegralCast" (.num a.answer) = .ok (.num a.answer) :=
    congrArg Except.ok (Automatic.Site.literal_int f.call ok.answer)
  refine To.step (u := .live (.cast l "NoOp" :: k) [.num a.answer] m) ?_ rfl ?_
  · change [applyCast i "IntegralCast" _ [.num a.answer] m] = _
    simp [applyCast,i,pop,integer,checked,Bind.bind,Except.bind]
    rfl
  refine To.step (u := .live k [.num a.answer] m) rfl rfl ?_
  refine To.step (u := .live (.leave :: exit) [.num a.answer] m) rfl rfl ?_
  refine Segment.one ?_ rfl
  change [State.live (cleanupCode m ++ exit) [.num a.answer] m] = _
  rw [cleanupCode,actions]
  rfl

theorem leave (ok : Conditions f a) :
    heap γ (returned f a n) ∗ values γ ok.window 0 a.full ∗ receipts γ f a ⊢
      wp p (.live (afterCall f) [.num a.answer] (returned f a n)) [] (finish a) := by
  apply (convert ok).wp
  have nz : (descriptor f a).bs.size ≠ 0 := by
    change ((buffer f).blocks.push _).size ≠ 0; simp
  have retire : To p (.live (cleanupCodeFor f a) [.num a.answer] (returned f a n))
      (.live exit [.num a.answer] (afterRange f a n).leave) :=
    (RangeSite.cleanup (d := a.d) (r := a.request) (n := n) nz).trans (Segment.one rfl rfl)
  apply retire.wp
  refine BIBase.Entails.trans ?_ wp_update
  iintro H
  imod cleanup ok $$ H with W
  imodintro
  have noOuter : (afterRange f a n).leave.actions = [] := by
    simp [Memory.actions,(reclaimed f a n).1,Memory.interleaveExits]
  unfold exit
  iapply (Arguments.mainReturn noOuter).wp (wp_end ?_) $$ W
  iintro _
  unfold finish results
  ipureintro
  rfl

theorem use_search (ok : Conditions f a) (spec : Spec p a.d) :
    heap γ (ready f a) ∗ values γ ok.window 0 a.full ∗ receipts γ f a ⊢
      wp p (.live (returnCode f a) [] (ready f a)) [] (finish a) := by
  apply prepare.wp
  have step := spec.framed (γ := γ) (i := ⟨.uint,.prvalue,f.call⟩)
    (k := afterCall f) (vs := []) (left := a.left) (xs := a.xs) (right := a.right)
    ok.inputs rfl rfl (fun _ _ => rfl) ok.room ok.dataArg ok.rangeArg
  refine step [] (finish a) (receipts γ f a) ?_
  intro e out word
  unfold retained
  iintro ⟨W,⟨%facts,H⟩,R⟩
  obtain ⟨rfl,rfl,rfl⟩ := facts
  have finishCall : heap γ
      {ready f a with blocks := Object.holes (ready f a).blocks (a.mode.slots ok.window.key a.xs)} ∗
      values γ ok.window 0 (a.left ++ a.xs ++ a.right) ∗ receipts γ f a ⊢
      wp p (resume (afterCall f) [] (.value (.num (result ok.window a.xs)))
        {ready f a with blocks := Object.holes (ready f a).blocks (a.mode.slots ok.window.key a.xs)})
        ([] ++ []) (finish a) := leave (n := a.mode.slots ok.window.key a.xs) (p := p) ok
  iapply finishCall $$ [$W $H $R]

end Theseus.Library.Search.Caller
