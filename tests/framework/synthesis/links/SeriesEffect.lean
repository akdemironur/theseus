import SeriesSchedule

/-! The schedule ends at the very store passed to the cleanup proof.
    The physical support check tracks the generation of every write. -/
namespace Theseus.Tests.SeriesSchedule
open Logic Logic.Indexed Framework.Physical RecurrenceSource
open InferSeries RecurrenceCases RecurrenceSeries RecurrenceActivation Templates

theorem physicalCall {p : Program} {n : Nat} {m : Memory} {k : Code} {vs args : Stack}
    {i : Info} {order : List Nat} (arm : Facts .series) (link : Header.Linked program p)
    (runtime : m.constantFloor = none) (nz : m.blocks.size ≠ 0)
    (bound : n ≤ 50000) (room : m.blocks.size + 3 ≤ 2^31) (phase : Object.Ordinary k)
    (given : gather order args = ([.num n],vs)) :
    ∃ mid, Changes m (done m mid) 3 (fun _ => False) ∧
      Recorded (activation m n) (total n) ((callBase m n).entry m) mid ∧
      To p (.live (.invoke i seriesDecl.key order :: k) args m)
        (.live k (.num (answer n) :: vs) (done m mid)) :=
  InferSeries.call link arm ledger runtime nz bound room phase given

theorem staleGeneration {e : Env} {i n : Nat} {m out : Memory}
    (start : StateAt e n RecurrenceCases.zero m) :
    ¬Edits m out (script e i ++ [.write e.vars.total (e.vars.gy+1)]) := by
  intro bad
  obtain ⟨b,slot⟩ := start.locals.y
  obtain ⟨c,prior,gen⟩ := bad.support (a := e.vars.total) (g := e.vars.gy+1)
    (.inr (by simp [writes]))
  cases Option.some.inj (Option.some.inj (slot.present.symm.trans prior))
  have eq := slot.gen
  omega

theorem missingSecond (e : Env) (i : Nat) :
    (writes (script e (i+1))).length ≠ 2*i+1 := by
  rw [(accounting e (i+1)).1]
  omega

#print axioms physicalCall
#print axioms staleGeneration
#print axioms missingSecond
end Theseus.Tests.SeriesSchedule
