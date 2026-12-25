import Theseus.Applications.SeekClient.Start

/-! Discharge every outstanding array and range ticket and check the
store before main returns. This is a live-state fact, independent of
the final return value. -/
noncomputable section
namespace Theseus.Applications.SeekClient
open Library Library.Search Library.Search.Caller
open Logic Logic.Indexed Logic.Indexed.Automatic Iris Iris.BI
local bi (IProp CppGF)

variable (f : File) (a : Input) (n : Nat)

theorem reclaimed :
    (afterRange f a n).leave.scopes = [{}] ∧
      (∀ (j : Nat) b, (afterRange f a n).leave.blocks[j]? ≠ some (some b)) :=
  drained f a n (clean f a n)

variable {f a n} {p : Program} {γ : GName}

theorem cleanup (ok : Conditions f a) :
    heap γ (returned f a n) ∗ values γ ok.window 0 a.full ∗ receipts γ f a ⊢
      |==> heap γ (afterRange f a n).leave := by
  have collect : heap γ (returned f a n) ∗ tickets γ ((descriptor f a).owned a.d a.request) ⊢
      |==> heap γ (afterRange f a n) := RangeSite.collect rfl
  unfold receipts
  iintro ⟨W,H,O,T⟩
  imod collect $$ [$W $T] with W
  iapply retireArray ok $$ [$W $H $O]

end Theseus.Applications.SeekClient
