import Theseus.Library.Mini.Create
import Theseus.Library.Mini.Read

/-! A caller uses only public contracts to create an empty vector and
read its size, retaining its own plan permissions throughout the call. -/
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library.Mini
open Iris Iris.BI
local bi (IProp CppGF)

example {p : Program} {v : Library.Mini.View} {pv : PlanView} {f : Fresh} {r : Plan} {b : Budget}
    {γ : GName} {k : Code} {vs : Stack} {w : Word} {Φ : Post} {ctor call cast obj : Info}
    {actual : Expr} {pos : String}
    (init : Constructor p v pv) (reads : Observers p v) (type : ctor.ty = ty)
    (plan : pv.live r f.before) (ref : Eval p actual f.destination (.loc r.loc) f.destination)
    (room : f.bs.size + 7 ≤ 2^31) (ok : Object.Ordinary k)
    (next : ∀ out, v.live f.site (Library.Mini.State.empty r) out → pv.live r out →
      out.blocks.size = f.bs.size + 7 →
      heap γ out ∗ v.own γ f.site (Library.Mini.State.empty r) ∗ pv.own γ r b ⊢
        wp p (.live k (.num 0 :: vs) out) w Φ) :
    heap γ f.before ∗ pv.own γ r b ⊢ wp p
      (.live (.exec (f.stmt ctor actual) :: .eval (.call call sizeName [
        .unary ⟨.ptr ty,.prvalue,pos⟩ "&" false (.cast cast "NoOp" (.var obj f.id))]) :: k)
        vs f.before) w Φ := by
  apply init.use type plan ref (by omega)
  intro mid created still valid
  have receiver := Library.Mini.View.receiver (p := p) (c := cast)
    (cat := .prvalue) (loc := pos) valid (Eval.var (i := obj) created.lookup)
  apply (reads.readSize valid receiver ok (by rw [created.size]; exact room)).use
  intro out live step
  apply next out live
  · exact pv.extend still (fun j lt _ => step.same j lt id) (step.runtime created.runtime)
  · rw [step.size,created.size]
