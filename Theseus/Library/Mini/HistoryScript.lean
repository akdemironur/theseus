import Theseus.Library.Mini.HistoryEntry
import Theseus.Library.Mini.HistoryRules
import Theseus.Library.Reverse.ClientArray

/-! Operand discharge for the sublanguage whose preconditions hold in
every reachable vector state. No initial size, capacity or failure
schedule is fixed. Other methods use the state-dependent Operand rules. -/
namespace Theseus.Library.Mini.History
open Logic Logic.Indexed

variable {v : View} {s : Site} {q : State} {m : Memory} {p : Program} {pv : PlanView}
  {b : Budget} {borrow : Append.SourceView} {xs : List Line}

theorem Line.operand (live : v.live s q m) (name : m.lookup s.id = .ok (.loc s.loc))
    (l : Line) (fits : l.valid) : Operand p borrow s m q (l.call s.id).expr l.op := by
  have var : Eval p (target s.id l.pos) m (.loc s.loc) m := Eval.var name
  have ref : Eval p (direct s.id l.pos) m (.ptr s.loc) m :=
    Object.addressOf var (v.address live)
  have read : Eval p (reader s.id l.pos) m (.ptr s.loc) m := View.receiver (v := v) live var
  rcases l with ⟨id,pos,action⟩
  cases action with
  | size => exact .size read
  | capacity => exact .capacity read
  | clear => exact .clear ref
  | reserve move amount arg =>
    have lit : Eval p (.lit ⟨.int,.prvalue,arg⟩ amount) m (.num amount) m := by
      rw [← Automatic.Site.literal_int arg (show Fits amount from fits)]
      exact Eval.lit
    cases move
    · exact .reserve ref lit fits
    · exact .move ref lit fits

theorem script (live : v.live s q m) (name : m.lookup s.id = .ok (.loc s.loc))
    (valid : ∀ l ∈ xs, Line.valid l) :
    Admits p v pv borrow s m q b (xs.map (Line.call s.id)) (xs.map Line.op) := by
  induction xs generalizing m q b with
  | nil => exact .nil
  | cons l xs ih =>
    have inner : v.live s q m.enter :=
      v.extend live (fun _ _ _ => rfl) (v.runtime (m := m) live)
    refine .cons (Line.operand (v := v) inner ?_ l (valid _ List.mem_cons_self)) ?_
    · exact name
    intro out u c r d _ effect _ ready
    refine ih ready.vector ?_ (fun a mem => valid a (List.mem_cons_of_mem _ mem))
    simpa only [Memory.lookup,effect.added.scopes] using name

end Theseus.Library.Mini.History
