import Theseus.Library.Unique.Declare

/-! A release inside another owner's initializer. The pending root
survives the method call, which empties the source before adoption. -/
noncomputable section
namespace Theseus.Library.Unique
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {γ : GName} {f : Fresh} {k : Code} {vs : Stack}
  {o i : Info} {e : Expr} {d : Site} {h : Holding}

def transferred (V : View) (γ : GName) (f : Fresh) (d : Site) (h : Holding) : Ensures :=
  fun e out ev => iprop(∃ mid : Memory,
    ⌜e = .fall ∧ ev = [] ∧ Post f.destination mid 2 (· = d.member) none ∧
      Created f mid out 3 (fun _ => False) ∧ V.valid out (f.site mid) h ∧ V.valid out d none⌝ ∗
    V.own γ (f.site mid) h ∗ V.own γ d none)

theorem Spec.readopt (spec : Spec p V) (type : i.ty = ty)
    (self : Eval p e f.destination (.ptr d.loc) f.destination)
    (valid : V.valid f.before d h) (rt : f.before.constantFloor = none)
    (ordinary : Object.Ordinary k) (room : f.bs.size + 6 ≤ 2^31) :
    Rule γ p (.live (.exec (f.stmt i adoptName [.call o releaseName [e]]) :: k) vs f.before)
      f.before (V.own γ d h) k vs (transferred V γ f d h) := by
  intro hist post frame next
  have lt : d.member < f.bs.size := (V.bound valid.1).1
  have nz : f.bs.size ≠ 0 := by omega
  have pending := f.pending nz rt
  have size : f.destination.blocks.size = f.bs.size + 1 := Array.size_push _
  have release := (spec.release γ _ d h (f.tail i adoptName k) vs
    (fun _ _ => ordinary _ _) (V.reserve valid) (by omega)).nullary (i := o) self
  apply To.wp (Fresh.begin_arg (by omega))
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨W,H,F⟩
  imod f.issue nz rt $$ W with ⟨W,R⟩
  imodintro
  iapply release hist post iprop(reservation γ f ∗ frame) (fun exit mid word => by
    unfold released
    iintro ⟨W,⟨%facts,D,A⟩,R,F⟩
    obtain ⟨rfl,rfl,live,target,step⟩ := facts
    have start : Pending f mid := ⟨nz,step.scopes.trans pending.scopes,
      (step.other _ pending.bound (Ne.symm (Nat.ne_of_lt lt)) (by simp)).trans pending.root,
      by simpa [Memory.constantFloor,step.scopes] using pending.runtime⟩
    have adopt := spec.adopt γ f _ i h k vs start type target (by rw [step.size,size]; omega)
    simp only [resume,List.append_nil]
    iapply adopt hist post iprop(V.own γ d none ∗ frame) (fun exit out word => by
      unfold created
      iintro ⟨W,⟨%facts,C⟩,D,F⟩
      obtain ⟨rfl,rfl,endStep,ok⟩ := facts
      have earlier : V.live out d := V.frame live (by
        intro j w
        apply endStep.other j (V.in_bounds live w) _ id
        have before := (V.bound live).2
        rcases w with rfl|rfl <;> omega)
      iapply next .fall out []
      unfold transferred
      iframe W F
      iexists mid
      iframe C D
      ipureintro
      exact ⟨rfl,rfl,step,endStep,ok,earlier,trivial⟩)
    iframe)
  iframe

end Theseus.Library.Unique
