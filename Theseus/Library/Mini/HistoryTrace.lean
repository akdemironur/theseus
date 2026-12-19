import Theseus.Library.Mini.HistoryAPI

/-! Accumulate retired slots, surviving identities and destruction
observations across an arbitrary finite trace, including caught failures. -/
namespace Theseus.Library.Mini.History
open Logic Logic.Indexed

variable {m mid out : Memory} {q u v : State} {b c f : Budget} {s : Site}
  {ops more : List Op} {rs ts : List Record} {n count d : Nat}

theorem slots_head (n count : Nat) : 9*n+27 ≤ slots n (count+1) := by
  unfold slots
  rw [Nat.succ_mul count];omega

theorem slots_cons {k : Nat} (size : k ≤ n+1) (step : d ≤ 9*n+27) :
    d + slots k count ≤ slots n (count+1) := by
  unfold slots
  rw [Nat.succ_mul count]
  have le : count * (9*(k+count)+27) ≤ count * (9*(n+(count+1))+27) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

theorem Trace.cost (h : Trace s m q b ops out u c rs) :
    ∃ d, Effect m out s q u d ∧ d ≤ slots q.size ops.length := by
  induction h with
  | nil => exact ⟨0,.refl _ _ _,Nat.zero_le _⟩
  | cons step effect le _ ih =>
    obtain ⟨_,later,cost⟩ := ih
    exact ⟨_,effect.trans later,Nat.le_trans (Nat.add_le_add_left cost _) (slots_cons step.bound le)⟩

theorem Trace.append (first : Trace s m q b ops mid u c rs) (second : Trace s mid u c more out v f ts) :
    Trace s m q b (ops ++ more) out v f (rs ++ ts) := by
  induction first with
  | nil => exact second
  | cons step effect le _ ih => exact .cons step effect le (ih second)

theorem Trace.length (h : Trace s m q b ops out u c rs) : rs.length = ops.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

theorem Trace.conservation (h : Trace s m q b ops out u c rs) {j : Nat} {block : Block}
    (live : out.blocks[j]? = some (some block)) :
    u.touches s j ∨ (m.blocks[j]? = some (some block) ∧ ¬q.touches s j) :=
  h.cost.choose_spec.1.cover live

theorem Trace.no_leak (h : Trace s m q b ops out u c rs) {j : Nat}
    (lo : m.blocks.size ≤ j) (hi : j < out.blocks.size) (old : ¬u.dynamic j) :
    out.blocks[j]? = some none :=
  h.cost.choose_spec.1.added.holes j lo hi old

theorem Trace.rollback {a : Op} {code : Int} {word : Word}
    (h : Trace s m q b [a] out u c [fail code word]) :
    u = q ∧ (code = 71 ∨ code = 72 ∨ code = 73) := by
  cases h with
  | cons first _ _ rest =>
    cases rest
    exact first.rollback

end Theseus.Library.Mini.History
