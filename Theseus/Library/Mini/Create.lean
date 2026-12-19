import Theseus.Library.Mini.Automatic
import Theseus.Library.Mini.PlanContract

/-! Public declaration rule. Neither the incoming budget nor any other
object referring to the plan has to be surrendered by the caller. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def Created.result (γ : GName) (v : View) (pv : PlanView) (f : Fresh) (r : Plan) :
    Ensures := fun exit out events => iprop(
      ⌜exit = .fall ∧ events = [] ∧ Created f out ∧ pv.live r out ∧
        v.live f.site (State.empty r) out⌝ ∗ v.own γ f.site (State.empty r))

def Constructor (p : Program) (v : View) (pv : PlanView) : Prop :=
  ∀ {γ f r i arg k vs}, (i : Info).ty = ty → pv.live r (Fresh.before f) →
    Eval p arg f.destination (.loc r.loc) f.destination → f.bs.size + 6 ≤ 2^31 →
    Rule γ p (.live (.exec (f.stmt i arg) :: k) vs f.before) f.before iprop(emp)
      k vs (Created.result γ v pv f r)

variable {p : Program} {v : View} {pv : PlanView} {γ : GName} {f : Fresh} {r : Plan}
  {i : Info} {arg : Expr} {k : Code} {vs : Stack} {R : Assertion} {w : Word} {Φ : Post}

theorem Created.lookup {out : Memory} (h : Created f out) :
    out.lookup f.id = .ok (.loc f.site.loc) := by
  simp [Memory.lookup,h.scopes,Fresh.scheduled,Memory.schedule,Fresh.named,List.lookup]
  rfl

theorem Constructor.use (spec : Constructor p v pv) (type : i.ty = ty)
    (plan : pv.live r f.before) (reference : Eval p arg f.destination (.loc r.loc) f.destination)
    (room : f.bs.size + 6 ≤ 2^31)
    (next : ∀ out, Created f out → pv.live r out → v.live f.site (State.empty r) out →
      heap γ out ∗ v.own γ f.site (State.empty r) ∗ R ⊢ wp p (.live k vs out) w Φ) :
    heap γ f.before ∗ R ⊢ wp p (.live (.exec (f.stmt i arg) :: k) vs f.before) w Φ := by
  iintro ⟨H,F⟩
  iapply spec (γ := γ) (k := k) (vs := vs) type plan reference room w Φ R (fun exit out events => by
    unfold Created.result
    iintro ⟨H,⟨%post,V⟩,F⟩
    obtain ⟨rfl,rfl,created,live,valid⟩ := post
    simp only [resume,List.append_nil]
    iapply next out created live valid $$ [$H $V $F])
  iframe

end Theseus.Library.Mini
