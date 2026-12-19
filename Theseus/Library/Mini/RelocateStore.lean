import Theseus.Library.Mini.RelocateFrame
import Theseus.Library.Mini.AppendPublish

/-! The temporary owns a table with a null spare slot. Initializing
that slot and increasing the count use the same physical publication
rule as append. Only the field expressions and the cleanup scope differ. -/
namespace Theseus.Library.Mini.Relocate
open Logic Logic.Indexed

def place := tmpSlot "133:7" (Source.refLoad "d30" "133:16" Source.count)
def tail (k : Code) := Instr.drop :: .exec increase :: k
def lhsCode (k : Code) : Code :=
  .eval place :: .binary (Source.info "133:7" ptrTy .lvalue) "=" true :: .leave :: tail k

variable {p : Program} {m : Memory} {t : Site} {u : State} {b : Budget}
  {x : Item} {tab : Block} {k : Code} {vs : Stack}

theorem begin_install :
    To p (.live (.exec install :: .exec increase :: k) vs m)
      (.live (.eval placeholder :: lhsCode k) vs m.enter) := by
  let i := Source.info "133:7" ptrTy .lvalue
  let e := Expr.binary i "=" place placeholder
  refine To.step (u := .live (.eval (.cleanup i e) :: tail k) vs m) rfl rfl ?_
  refine To.step (u := .live (.eval e :: .leave :: tail k) vs m.enter) rfl rfl ?_
  exact Segment.one rfl rfl

theorem write (v : VectorAt m t u) (look : m.lookup "d30" = .ok (.loc t.loc))
    (live : LiveTable m u.table tab u.items u.cap) (space : u.size < u.cap) :
    To p (.live (lhsCode k) (.ptr x.loc :: vs) m.enter)
      (.live (.exec increase :: k) vs (Append.bind m u tab x)) := by
  have table := live.table.transport (out := m.enter) rfl v.count.runtime
  have here := v.transport (out := m.enter) (fun _ _ _ => rfl) v.count.runtime
  have name : m.enter.lookup "d30" = .ok (.loc t.loc) := look
  have idx := slots_spare (xs := u.items) (Nat.le_refl _) space
  have left := table.at_index (p := p) (ia := Source.info "133:7" ptrTy .lvalue)
    (here.read .data name "133:7") (here.read .count name "133:16") idx
  refine (finish_assign (v := .ptr x.loc) (vs := vs) (k := .leave :: tail k)
    (i := Source.info "133:7" ptrTy .lvalue) left (table.slot _ _ idx)).trans ?_
  exact (Arguments.leave rfl).trans (Segment.one rfl rfl)

theorem increment (v : VectorAt m t u) (look : m.lookup "d30" = .ok (.loc t.loc))
    (legal : (u.push x).Legal) :
    Exec p increase m (Append.increase m t u x) := by
  have le := Nat.le_trans legal.space legal.limit
  rw [State.push_size] at le
  have fits : Fits ((u.size : Int) + 1) := by unfold Fits;unfold limit at le;omega
  have one : Eval p (.lit (Source.info "134:16") 1) m (.num 1) m := Eval.lit
  have step := eval_increase (i := Source.info "134:7" .int .lvalue) rfl one
    (v.select .count look "134:7") v.count fits
  rw [show (u.size : Int) + 1 = (u.push x).size by rw [State.push_size]; simp] at step
  exact Exec.discard step

theorem store (h : Ready m t u) (look : m.lookup "d30" = .ok (.loc t.loc))
    (plan : PlanAt m u.plan b) (item : ItemAt m u.plan x)
    (fresh : ∀ j, x.owns j → ¬u.touches t j)
    (space : u.size < u.cap) (fits : Fits x.value) :
    ∃ out, To p (.live (lhsCode k) (.ptr x.loc :: vs) m.enter) (.live k vs out) ∧
      Changes m out 0 (Append.targets t u) ∧ Ready out t (u.push x) ∧ PlanAt out u.plan b := by
  obtain ⟨_,tab⟩ := Append.spare h space
  obtain ⟨v,legal,all,after,paid⟩ := Append.stored h plan item fresh space fits tab
  exact ⟨_,(write h.vector look tab space).trans (increment v look legal _ _),all,after,paid⟩

end Theseus.Library.Mini.Relocate
