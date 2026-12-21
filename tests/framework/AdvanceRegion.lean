import Accumulator
import Shift
import Theseus.Framework.TransportBody

/-! Check the moved accumulator body for all scalar results and both
    paths after the guard. No bound or arithmetic correctness hypothesis
    occurs in this certificate. -/
namespace AdvanceRegion
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library
open Theseus.Framework.Transport (Region)
open CoreLife (outgoing)
open ShiftTest (a)
open Accumulator

variable {dst : Program} {m : Memory} {s : Site} {k : Code} {n : Int} {vs : Stack}

private theorem returns :
    Region a Pair.a dst k
      (.live [.jump .ret,.endCall advanceDef.key .bool,.barrier] vs
        (Method.frame cls s.loc .none m)) := by
  apply Region.jump (out := [.leave,.barrier]) rfl rfl
  have none : (Method.frame cls s.loc .none m).actions = [] := by
    have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [Memory.actions,Method.frame,Method.scope,empty]
  exact .leave none (.barrier .cut)

private theorem finish :
    Region a Pair.a dst k
      (.live (.exec finishStmt :: tail []) vs (inside m s)) := by
  apply Region.ret
  refine Region.Reads.lit _ _ ?_
  apply Region.jump (out := [.leave,.jump .ret,.endCall advanceDef.key .bool,.barrier]) rfl rfl
  exact .leave rfl (returns (s := s) (m := m))

private theorem refusal :
    Region a Pair.a dst k
      (.live (.exec refuse :: rest []) vs (inside m s)) := by
  apply Region.block
  apply Region.ret
  refine Region.Reads.lit _ _ ?_
  apply Region.jump (out := .leave :: .jump .ret :: rest []) rfl rfl
  apply Region.leave rfl
  apply Region.jump (out := [.leave,.jump .ret,.endCall advanceDef.key .bool,.barrier]) rfl rfl
  exact .leave rfl (returns (s := s) (m := m))

private theorem writing (h : Ready m s n) :
    Region a Pair.a dst k (.live (rest []) vs (inside m s)) := by
  apply Region.discard
  apply Region.assign (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  refine Region.numeric (x := n) (y := 1) rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (Region.Reads.cast (Region.Reads.field (f := ⟨valueDef.field.id,false,some s.field,0⟩)
      h.direct rfl rfl) ((Method.slot h.slot).load (by simp))) Region.Reads.lit ?_
  intro w
  refine Region.Reads.field (f := ⟨valueDef.field.id,false,some s.field,0⟩)
    h.direct rfl rfl _ _ (Region.store (Method.slot h.slot) ?_)
  rw [Method.put_body h.slot]
  exact .drop (finish (s := s) (m := put m s.field (s.storage m) w))

theorem enters (h : Ready m s n) (room : m.blocks.size + 1 ≤ 2^31)
    (i : Info) (k : Code) (vs : Stack) :
    ∀ t ∈ outgoing Pair.a (.live [.invoke i advanceDef.key [0]] (.ptr s.loc :: vs) m),
      Region a Pair.a dst k t := by
  have first := Method.invoke_eq (arg := .none) (cls := cls) (i := i) (vs := vs)
    (code := advanceDef.fn.body) (result := .bool) (barrier := true)
    (args := .ptr s.loc :: vs) (order := [0]) (k := []) rfl advanceDef.found rfl
    h.direct.runtime room trivial h.direct.mostDerived (h.direct.checkCall (.inl rfl))
    h.direct.recordName rfl
  rw [first]
  intro t mem
  obtain rfl := List.mem_singleton.mp mem
  apply Region.seq
  apply Region.block
  apply Region.branch
  refine Region.numeric (x := n) (y := 10) rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (Region.Reads.cast (Region.Reads.field (f := ⟨valueDef.field.id,false,some s.field,0⟩)
      h.direct rfl rfl) ((Method.slot h.slot).load (by simp))) Region.Reads.lit ?_
  intro _
  exact .choose (refusal (m := m) (s := s)) (.skip (writing h))

#print axioms enters

end AdvanceRegion
