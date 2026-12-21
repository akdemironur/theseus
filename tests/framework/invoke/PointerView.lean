import Theseus.Applications.OwnerModel
import Theseus.Framework.InvokeCell

/-! Representation-only lemmas. These hold for every old and new point,
every lawful site, every cost and every ghost name. No operation or
result is specified by a field store. -/
noncomputable section
namespace InvokeCases
open Theseus Theseus.Framework Theseus.Logic.Indexed Theseus.Logic
open Theseus.Applications.Owner Theseus.Library Theseus.Library.Unique Iris Iris.BI
local bi (IProp CppGF)

private theorem store {m : Memory} {s : Site} {q r : Point} (cost : Nat)
    (ok : Ready m s q) (valid : Target m r) :
    let out := Method.padded (update m s q r) cost
    Unique.Layout out s ∧ Target out q ∧ Post m out cost (· = s.member) none ∧
      ∀ γ, iprop(heap γ m ∗ handle γ s q ⊢ |==> (heap γ out ∗ handle γ s r)) := by
  intro out
  have write := ok.write valid
  have ready : Ready out s r :=
    write.transport write.runtime (fun _ lt _ => Object.holes_at lt cost)
  have effects : Changes m out cost (· = s.member) :=
    by simpa only [Nat.zero_add,out,update,Method.padded] using (Changes.write (W := (· = s.member)) ok.cell (ptr r) rfl).trans (Changes.holes _ cost _)
  have kept := ok.target.transport (out := out) (fun j point lt =>
    effects.same j lt (fun eq => outside ok _ (.inr eq) point))
  have post : Post m out cost (· = s.member) none :=
    ⟨effects.scopes,effects.size,fun j lt away _ => effects.same j lt away,
      effects.retired,by simp,fun j b _ present => effects.shape j b present⟩
  refine ⟨ready.layout,kept,post,?_⟩
  intro γ
  have revise := handle.transfer (γ := γ) (q := q) (h := none)
    ok.layout trivial ready post (fun _ eq => .inr eq)
  iintro ⟨W,H⟩
  simp only [asset] at revise
  iapply revise $$ [$W $H]

def pointerView : Invoke.Cell Site Point where
  loc := Site.loc
  field := Site.field
  cls := Unique.cls
  key := Applications.Owner.field
  header := Site.header
  contents := Site.image
  gen := 0
  ty := .ptr .int
  value := ptr
  addr := baseAddress
  pointer := addressValue
  live := Unique.Layout
  valid := Target
  ready := Ready
  hold := handle
  report m out n s := Post m out n (· = s.member) none
  recover := handle.ready
  slot := pointer
  store := store

end InvokeCases
