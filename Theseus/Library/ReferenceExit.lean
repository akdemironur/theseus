import Theseus.Library.MethodExit

/-! A method taking a reference can reclaim storage in its body.
Discharging the call frame only retires its private receiver. -/
namespace Theseus.Library.Method.Returning
open Logic Logic.Indexed

variable {m out : Memory} {cls fn name id : String} {a ref : Addr}
  {p : Program} {k : Code} {vs : Stack} {W E : Nat → Prop} {d : Nat}
  {i : Info} {e : Expr} {v : Value} {ty : Ty} {arg : Arg}

theorem reclaimed (h : Reclaim (body cls a (.record id name ref) m) out d W E)
    (rt : m.constantFloor = none) (outside : ¬ W m.blocks.size) :
    Returning m out cls a (.record id name ref) ∧ Reclaim m (restored m out) (d+1) W E := by
  let raw : Memory := ⟨out.blocks,(body cls a .none m).scopes⟩
  have step : Reclaim (body cls a .none m) raw d W E :=
    ⟨rfl,Method.runtime rt,h.size,h.holes,h.dead,h.freed,h.same⟩
  refine ⟨⟨h.scopes,rfl,?_⟩,restored_change (out := raw) step rt⟩
  rw [h.same _ (by simp [body,Memory.enter,frame,Arg.attach]) outside]
  simp [body,Memory.enter,frame,Arg.attach]

theorem returnValue (h : Returning m out cls a arg) (value : Eval p e out v out) :
    To p (.live (.exec (.ret (some e)) :: .leave :: .endCall fn ty :: .barrier :: k) vs out)
      (.live k (v :: vs) (restored m out)) := by
  obtain ⟨empty,pending,back⟩ := h.close
  refine (Arguments.ret value).trans ((Arguments.jumpScope empty).trans ?_)
  refine To.step (u := .live (.leave :: .barrier :: k) (v :: vs) out.leave) rfl rfl ?_
  rw [← back]
  exact (To.leave pending).trans (Segment.one rfl rfl)

end Theseus.Library.Method.Returning
