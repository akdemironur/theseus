import SearchLoop

namespace App
open Theseus Framework Framework.Buffer.Scalar Logic

theorem ready (xs : List Int) (key : Int) :
    callReady (Witness.caller xs) Witness.base xs key [0, 1, 2]
      (arguments Witness.base xs key).reverse [] :=
  ⟨rfl, by change 1 < 2; decide, Witness.live xs,
    by change 2 + privateSlots ≤ 2^31; decide, rfl⟩

theorem result : Claim program := by
  refine ⟨⟨[2,7,7], 7, by unfold allowed; decide⟩, fun xs key _ => ⟨_, _, _, ready xs key⟩, ?_⟩
  intro m a xs key i k vs order stack valid premises
  obtain ⟨runtime, within, live, room, gathered⟩ := premises
  let view : View := ⟨m, a, xs, runtime, within, by
    intro j x h
    obtain ⟨b, nz, present, bound, ty, phase, stored, scalar⟩ := live j x h
    exact ⟨b, b.generation,
      ⟨nz, present, bound, ty, rfl, phase, stored, trivial, runtime⟩, scalar⟩⟩
  obtain ⟨fits, out, frame, run⟩ := correct view key valid room i k vs order stack gathered
  exact ⟨fits.1, fits.2, out,
    ⟨rfl, frame.visible.scopes, fun j h => (frame.same j h).symm⟩,
    ⟨frame.size, frame.visible.retired⟩, run.sound⟩

example : objective [] 7 = 0 ∧ objective [2,7,7] 7 = 1 ∧
    objective [2,7,7] 8 = 3 ∧ objective [2,7,9] 8 = 2 := by decide

end App
