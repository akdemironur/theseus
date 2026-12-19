import Theseus.Applications.SeekClient.Cleanup

/-! Return conversion and cleanup for a call in a return statement.
The search result is small enough to be represented exactly as an int. -/
noncomputable section
namespace Theseus.Applications.SeekClient
open Library Library.Search Library.Search.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {γ : GName} {a : Input} {f : File} {n : Nat} {z : Int}

def afterCall (f : File) : Code :=
  [.cast ⟨.int,.prvalue,f.call⟩ "IntegralCast",
   .cast ⟨.int,.prvalue,f.conversion⟩ "NoOp",.jump .ret,.leave,.endCall "main" .int]

theorem prepare : To p (.live (returnCode f a) [] (returned f a n))
    (.live (.eval (call f a) :: afterCall f) [] (returned f a n)) := by
  let cast := Expr.cast ⟨.int,.prvalue,f.call⟩ "IntegralCast" (call f a)
  let whole := Expr.cast ⟨.int,.prvalue,f.conversion⟩ "NoOp" cast
  let k := [Instr.jump .ret,.leave,.endCall "main" .int]
  refine To.step (u := .live (.eval whole :: k) [] (returned f a n)) rfl rfl ?_
  refine To.step (u := .live (.eval cast :: .cast ⟨.int,.prvalue,f.conversion⟩ "NoOp" :: k)
    [] (returned f a n)) rfl rfl ?_
  exact Segment.one rfl rfl

def cleanupCodeFor (f : File) (a : Input) : Code :=
  .destroy "" (.loc (descriptor f a).loc) :: .expire :: exit

theorem convert (ok : Conditions f a) :
    To p (.live (afterCall f) [.num a.answer] (returned f a n))
      (.live (.leave :: exit) [.num a.answer] (returned f a n)) := by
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
  exact Segment.one rfl rfl

theorem beginCleanup :
    To p (.live (.leave :: exit) [.num z] (returned f a n))
      (.live (cleanupCodeFor f a) [.num z] (returned f a n)) := by
  let m := returned f a n
  refine Segment.one ?_ rfl
  change [State.live (cleanupCode m ++ exit) [.num z] m] = _
  rw [cleanupCode,actions]
  rfl

theorem leave (ok : Conditions f a) :
    heap γ (returned f a n) ∗ values γ ok.window 0 a.full ∗ receipts γ f a ⊢
      wp p (.live (.leave :: exit) [.num z] (returned f a n)) [] (finish z) := by
  apply beginCleanup.wp
  have nz : (descriptor f a).bs.size ≠ 0 := by
    change ((buffer f).blocks.push _).size ≠ 0; simp
  have retire : To p (.live (cleanupCodeFor f a) [.num z] (returned f a n))
      (.live exit [.num z] (afterRange f a n).leave) :=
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

end Theseus.Applications.SeekClient
