import Theseus.Framework.Inspect
import Theseus.Framework.RangeClientMode
import Theseus.Framework.SpatialPlan
import Program

/-! Open consumers of clear_all. No provider proof enters this module. -/
namespace Theseus.Tests.InspectErase
open Framework Framework.Buffer Framework.Buffer.Caller Erase Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

abbrev Spec := Contract program "_Z9clear_allPii" (fun xs => xs.length ≤ 2147483647)
  (fun _ => 2) (fun xs => List.replicate xs.length 0)

theorem caller (spec : Spec) : VerifiedMain program (· = 17) (fun _ => False) := by
  unfold Spec at spec
  apply verify
  case entry => rfl
  apply Main.array
  case cert => rfl
  case size => decide
  case positive => decide
  case fits =>
    intro z h
    simp [contents] at h
    unfold Fits
    omega
  cpp_inspect
    | cpp_probe_at [] =>
      clear spec
      cpp_buffer_call
    | cpp_probe_at [] =>
      have duplicate := spec
      cpp_buffer_call
    | cpp_replay_at [] => cpp_buffer_call
  repeat' cpp_buffer_next

/-- The same middle three cells and two untouched endpoint cells as in main.
Here they are already split, with arbitrary base, generation and caller store.
The range and argument evaluations are hypotheses only for this open rule. -/
theorem middle (spec : Spec) {γ : GName} {m : Memory} {a : Addr} {g : Nat}
    {i : Info} {arg len : Expr}
    (ptr : Eval program arg m (.ptr (advance a 1)) m)
    (size : Eval program len m (.num 3) m)
    (live : Range m (advance a 1) 3) (room : m.blocks.size + 2 ≤ 2^31) :
    Expression γ program (.call i "_Z9clear_allPii" [arg,len]) m
      iprop(slice γ a g [8] ∗ slice γ (advance a 1) g [3,3,5] ∗ slice γ (advance a 4) g [9])
      (fun e out ev => iprop((⌜e = .value .unit ∧ ev = [] ∧ Footprint m out (advance a 1) 2⌝ ∗
         slice γ (advance a 1) g [0,0,0]) ∗ slice γ a g [8] ∗ slice γ (advance a 4) g [9])) := by
  intro k vs
  apply Take.rule (F := iprop(slice γ a g [8] ∗ slice γ (advance a 4) g [9]))
    (spec γ m (advance a 1) g [3,3,5] i arg len ptr size live (by decide) room k vs)
  · cpp_inspect
      | cpp_probe_at [] =>
        set_option theseus.spatialAttempts 0 in
          cpp_reserve
      | cpp_replay_at [] => cpp_reserve
  · intro e out ev
    exact .rfl

#print axioms caller
#print axioms middle

end Theseus.Tests.InspectErase
