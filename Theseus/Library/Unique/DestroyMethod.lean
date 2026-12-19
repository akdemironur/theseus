import Theseus.Library.Unique.Destroy
import Theseus.Library.Unique.Destruction
import Theseus.Library.Unique.Methods

/-! Revoke the record and the optional allocation at destructor exit.
A second owner of the retired allocation contradicts heap agreement. -/
noncomputable section
namespace Theseus.Library.Unique
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {γ : GName} {m out : Memory} {s : Site} {h : Holding}

theorem retire (valid : concrete.valid m s h) (gone : Destroyed s (targetOf h) m out) :
    heap γ m ∗ concrete.own γ s h ⊢ |==> heap γ out := by
  have cover := (record.covers (q := targetOf h) valid.1).append (payload.covers (h := h) valid.2)
  have change := heap.exchange (γ := γ) (ys := []) cover (by simp) (by simp) (by simp)
    gone.other gone.runtime
  dsimp only [View.own,concrete,handle]
  iintro ⟨W,H,A⟩
  ihave T := payload.asset.2 $$ A
  ihave all := (tickets.append (record s (targetOf h)) (payload h)).2 $$ [$H $T]
  imod change $$ [$W $all] with ⟨W,-⟩
  imodintro
  iexact W

theorem destroy_spec (link : Header.Linked library p) : Destroy p concrete := by
  intro γ m s h k vs valid room
  have read : heap γ m ∗ concrete.own γ s h ⊢ ⌜Ready m s (targetOf h)⌝ := by
    dsimp only [View.own,concrete]
    iintro ⟨W,H,-⟩
    iapply handle.ready valid.1 valid.2 $$ [$W $H]
  apply Rule.inspect read
  intro ready
  obtain ⟨out,path,gone⟩ := destroy (k := k) (vs := vs) link ready room
  refine Rule.lift (out := out) (exit := .fall) path ?_
  iintro H
  imod retire valid gone $$ H with W
  imodintro
  iframe W
  ipureintro
  exact ⟨rfl,rfl,gone⟩

end Theseus.Library.Unique
