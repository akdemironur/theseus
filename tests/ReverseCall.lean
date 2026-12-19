import Theseus.Library.Reverse.Call
import Theseus.Library.Reverse.Instance
import Theseus.Logic.ManyRules

/-! The empty subrange needs no data slot. It still exercises parameter
binding, the signed guard and retirement of all three private allocations. -/

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library.Reverse

private theorem empty_call {m : Memory} {a : Addr} (r : Range m a 0)
    (room : m.blocks.size + cost 0 ≤ 2^31)
    (info : Info) (k : Code) (vs : Stack) :
    ∃ out, To program (.live (.invoke info source.fn [0,1] :: k) (.num 0 :: .ptr a :: vs) m)
      (.live k (.unit :: vs) out) ∧ Restored m out a 0 := by
  have entry := atLoop_at r source_valid
  have frame := atLoop_frame (s := source) r
  obtain ⟨exit,post,_⟩ := frame.exit (p := program) (len := 0) (k := k) (vs := vs) source_valid
  refine ⟨_,?_,post⟩
  refine (invoke_to_loop (vs := vs) matches_program source_valid r room rfl).trans ?_
  have test : Eval program source.test (atLoop source m a 0) (boolean false)
      (atLoop source m a 0) := entry.test (Invariant.start ([] : List Int)) (by decide)
  refine To.step (u := .live (loopTest source.test source.body .skip ++
    .leave :: .endCall source.fn .void :: k) vs (atLoop source m a 0)) rfl rfl ?_
  exact (test _ _).trans ((To.choose (b := false) rfl).trans exit)

private def row : Block :=
  {storage := .auto, ty := some .int, size := 2, fill := .num 42, cells := ∅}
private def m : Memory := {blocks := #[none,some row]}
private def last : Addr := ⟨1,2⟩

example (info : Info) (k : Code) (vs : Stack) :
    ∃ out, To program (.live (.invoke info source.fn [0,1] :: k) (.num 0 :: .ptr last :: vs) m)
      (.live k (.unit :: vs) out) ∧ Restored m out last 0 :=
  empty_call ⟨by decide,⟨row,rfl,rfl,rfl,by decide⟩,rfl⟩ (by decide) info k vs

-- A postcondition that recycles the three expired identities is false.
example {m : Memory} {a : Addr} : ¬ Restored m m a 0 := by
  intro h
  have size := h.size
  unfold cost at size
  omega
