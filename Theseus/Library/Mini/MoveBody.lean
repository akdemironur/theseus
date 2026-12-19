import Theseus.Library.Mini.Transfer
import Theseus.Library.Mini.AppendAbort

/-! The distinct assignment branch destroys the previous destination.
Its new dynamic storage is the exact old donor footprint. -/
namespace Theseus.Library.Mini.Transfer
open Logic Logic.Indexed

variable {m mid out : Memory} {s t : Site} {q r : State} {b : Budget}
  {p : Program} {k : Code} {vs : Stack}

theorem body (link : Header.Linked library p) (target : Ready m s q)
    (donor : Ready m t r) (plan : PlanAt m q.plan b) (legal : b.Legal)
    (shared : r.plan = q.plan) (apart : ∀ j, q.owns s j → ¬r.owns t j)
    (ctx : Context m s q) (look : m.lookup "d24" = .ok (.loc t.loc))
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 2*q.size + 1 ≤ 2^31) :
    ∃ out, Segment p (.live (Source.assignSteps.map Instr.exec ++ k) vs m)
        (.live k vs out) (releases q.items) ∧
      Reclaim m out (2*q.size+1) (writes s t q) q.dynamic ∧
      Ready out s r ∧ Ready out t (State.empty r.plan) ∧ PlanAt out q.plan (counted b q.items) := by
  let rest := (Source.takeFields ++ Source.assignReset).map Instr.exec ++ k
  have phase : Dispatch s .live rest := fun _ => ordinary _ _
  obtain ⟨mid,run,change,left,budget⟩ :=
    Mini.discard (vs := vs) link target ctx plan legal (.inl rfl) phase room "90:7" "91:7" "91:16"
  have kept (j : Nat) (owned : r.owns t j) : Kept m mid j :=
    fun lt => change.same j lt (fun hit => hit.elim (fun h => apart j h owned)
      (fun h => donor.layout.external j owned (shared.symm ▸ h)))
  have rplan : PlanLayout mid r.plan := shared.symm ▸ budget.layout
  have right := donor.replan rplan kept
  have binding : mid.lookup "d24" = .ok (.loc t.loc) := by
    simp only [Memory.lookup,change.scopes]; exact look
  have access : Access mid s q q.cleared t r :=
    ⟨ctx.keep change (fun _ a => a),left,right.vector,binding,
      fun j own hit => apart j (.inl own) (.inl hit)⟩
  obtain ⟨out,path,effect,l,d⟩ := transfer (p := p) (k := k) (vs := vs) access
  have old : Reclaim m mid (2*q.size+1) (writes s t q) q.dynamic :=
    change.mono (fun _ a => .inl a) (fun _ a => a)
  have new : Reclaim mid out 0 (writes s t q) (fun _ => False) :=
    ⟨effect.scopes,l.plan.runtime,effect.size,effect.retired,effect.dead,fun _ f => f.elim,
      fun j lt outside => effect.same j lt (fun hit => outside
        (hit.imp_left (fun h => .inl (.inl h))))⟩
  refine ⟨out,?_,(old.trans new).mono (fun _ a => a) (fun _ a => .inl a),
    updates (fun j hit => target.layout.external j (.inl hit)) right shared apart effect l d budget⟩
  have result := run.trans path
  rw [List.append_nil] at result
  exact result

theorem branch (link : Header.Linked library p) (target : Ready m s q)
    (donor : Ready m t r) (plan : PlanAt m q.plan b) (legal : b.Legal)
    (shared : r.plan = q.plan) (apart : ∀ j, q.owns s j → ¬r.owns t j)
    (ctx : Context m s q) (look : m.lookup "d24" = .ok (.loc t.loc))
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 2*q.size + 1 ≤ 2^31) :
    ∃ out, Segment p (.live (.exec (.block Source.assignSteps) :: k) vs m)
        (.live k vs out) (releases q.items) ∧
      Reclaim m out (2*q.size+1) (writes s t q) q.dynamic ∧
      Ready out s r ∧ Ready out t (State.empty r.plan) ∧ PlanAt out q.plan (counted b q.items) := by
  obtain ⟨out,run,change,left,right,budget⟩ := body (k := .leave :: k) (vs := vs)
    link target.enter donor.enter plan.enter legal shared apart ctx.enter look
      (fun m a => ordinary m a) room
  obtain ⟨leave,retired⟩ := change.block (p := p) (k := k) (vs := vs) target.runtime
  refine ⟨_,?_,retired,left.leaveBlock target.runtime,right.leaveBlock target.runtime,
    budget.leaveBlock target.runtime⟩
  have done := run.trans leave
  rw [List.append_nil] at done
  exact Arguments.block.trans done

end Theseus.Library.Mini.Transfer
