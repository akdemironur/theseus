import SeriesInstall

/-! Accumulate the sampled counter values newest first. Recover the
    actual order of the updates before deriving the final footprint. -/
namespace Theseus.Tests.SeriesHistory
open Logic Logic.Indexed RecurrenceSeries InferSeries

def Restore := ∀ xs : List Int,
  xs.foldl (fun acc value => value :: acc) [] = xs.reverse

inductive Samples (e : Env) (m : Memory) : List Int → Memory → Prop
  | start : Samples e m [] m
  | add {u out x xs} (past : Samples e m xs u) (pair : Tick e x u out) :
      Samples e m (xs ++ [x]) out

def Logged (e : Env) (i : Nat) (m out : Memory) :=
  ∃ xs : List Int, xs.length = i ∧
    Samples e m (xs.foldl (fun acc value => value :: acc) []) out

variable {e : Env} {i : Nat} {m u out : Memory} {x : Int}

theorem append (order : Restore) (old : Logged e i m u) (pair : Tick e x u out) :
    Logged e (i+1) m out := by
  obtain ⟨xs,rfl,prior⟩ := old
  refine ⟨x::xs,rfl,?_⟩
  rw [order] at prior ⊢
  rw [List.reverse_cons]
  exact prior.add pair

theorem frame {xs} (h : Samples e m xs out) : Changes m out 0 e.vars.writes := by
  induction h with
  | start => exact Changes.refl _ _
  | add _ pair past => exact past.trans pair.changes

def ordered (order : Restore) : Ledger where
  valid := Logged
  start := ⟨[],rfl,.start⟩
  next := append order
  finish := by
    rintro e i m out ⟨_,_,h⟩
    exact frame h

theorem wrongOrder : ¬ ∀ xs : List Int, xs.foldl (fun acc x => x :: acc) [] = xs := by
  intro wrong
  exact (by decide : [4,2,0] ≠ ([0,2,4] : List Int)) (wrong [0,2,4])

#print axioms frame
#print axioms wrongOrder
end Theseus.Tests.SeriesHistory
