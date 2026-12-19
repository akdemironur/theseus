import Theseus.Library.Mini.AppendCopy
import Theseus.Library.Mini.PopStep
import Theseus.Logic.Assignment

/-! Only the spare slot and the count change after the copy. In
particular all earlier element identities and borrows survive. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

variable {m out : Memory} {s : Site} {q : State} {x : Item} {b : Budget} {p : Program}
  {t : Block} {k : Code} {vs : Stack} {j : Nat}

theorem State.Legal.push (h : q.Legal) (space : q.size < q.cap) (fits : Fits x.value)
    (fresh : ∀ j, x.owns j → ¬ q.dynamic j) : (q.push x).Legal := by
  refine ⟨by rw [State.push_size];exact space,h.limit,?_,?_,?_⟩
  · intro y hy
    simp only [State.push,List.mem_append,List.mem_singleton] at hy
    rcases hy with hit|rfl
    · exact h.representable _ hit
    · exact fits
  · refine List.pairwise_append.mpr ⟨h.separate,by simp,?_⟩
    rintro y hy z hz
    obtain rfl := List.mem_singleton.mp hz
    exact fun j owned hit => fresh j hit (.inr ⟨y,hy,owned⟩)
  · intro mem
    rcases State.inside_push.mp mem with old|new
    · exact h.distinct old
    · exact fresh _ new (.inl ⟨by omega,rfl⟩)

namespace Append

def bind (m : Memory) (q : State) (t : Block) (x : Item) :=
  put m ⟨q.table,q.size⟩ t (.ptr x.loc)

def increase (m : Memory) (s : Site) (q : State) (x : Item) :=
  put m s.count (OneField.member s.root 16 .int (.num q.size)) (.num (q.push x).size)

theorem vector (v : VectorAt m s q) :
    VectorAt (increase m s q x) s (q.push x) := by
  have rt := v.count.runtime
  have root := v.layout.direct.transport (out := increase m s q x)
    (by simp [increase,put,Site.loc,Site.count]) rt
  have plan := v.plan.transport (out := increase m s q x)
    (by simp [increase,put,Site.plan,Site.count]) rt
  have data := v.data.transport (out := increase m s q x)
    (by simp [increase,put,Site.data,Site.count]) rt
  have count := v.count.after (w := .num (q.push x).size) trivial
  have capacity := v.capacity.transport (out := increase m s q x)
    (by simp [increase,put,Site.capacity,Site.count]) rt
  exact ⟨⟨root,⟨_,plan.present⟩,⟨_,data.present⟩,⟨_,count.present⟩,⟨_,capacity.present⟩⟩,
    plan,data,count,capacity⟩

theorem increment (v : VectorAt m s q) (ctx : Context m s q) (legal : (q.push x).Legal) :
    Exec p Source.appendInc m (increase m s q x) := by
  have eq : (q.size : Int) + 1 = (q.push x).size := by rw [State.push_size]; simp
  have fits : Fits ((q.size : Int) + 1) := by
    have le := Nat.le_trans legal.space legal.limit
    rw [State.push_size] at le
    unfold Fits
    unfold limit at le
    omega
  have one : Eval p (.lit (Source.info "60:10") 1) m (.num 1) m := Eval.lit
  have step := eval_increase (i := Source.info "60:5" .int .lvalue) rfl one
    ((ctx.inside v).count "60:5") v.count fits
  rw [eq] at step
  exact Exec.discard step

theorem write (v : VectorAt m s q) (ctx : Context m s q)
    (tab : LiveTable m q.table t q.items q.cap) (space : q.size < q.cap) :
    To p (.live (assign k) (.ptr x.loc :: vs) m.enter)
      (.live (.exec Source.appendInc :: exit k) vs (bind m q t x)) := by
  have table := tab.table.transport (out := m.enter) rfl v.count.runtime
  have here := ctx.enter.inside (v.transport (out := m.enter) (fun _ _ _ => rfl) v.count.runtime)
  have idx := slots_spare (xs := q.items) (Nat.le_refl _) space
  have lhs := table.at_index (p := p) (ia := Source.info "59:5" ptrTy .lvalue)
    (here.loadData "59:5") (here.loadCount "59:10") idx
  refine (finish_assign (v := .ptr x.loc) (vs := vs) (k := .leave :: rest k)
    (i := Source.info "59:5" ptrTy .lvalue) lhs (table.slot _ _ idx)).trans ?_
  exact (Arguments.leave rfl).trans (Segment.one rfl rfl)

end Append
end Theseus.Library.Mini
