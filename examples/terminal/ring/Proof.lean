import Spec

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Library.Ring
namespace App

theorem result : Claim program := by
  refine ⟨by decide +kernel, ?_⟩
  intro m a b n live count
  refine observe (result := .bool) live rfl rfl ?_
  have test : decide (n = 0) = ((n : Int) == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp
  rw [test]
  refine Eval.binary (x := n) (y := 0) ?_ (Eval.cast Eval.lit (by decide) rfl)
    rfl rfl rfl rfl
  obtain ⟨f,d,c,g,found,binding,slot⟩ := count
  have inside := live.inside (arg := .none)
  have member : (localMem a m).member (.loc a) sizeId = .ok (.loc d) := by
    simp [Memory.member,inside.recordAt,found,binding,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have room := (Array.getElem?_eq_some_iff.mp live.present).choose
  obtain ⟨_,ht,hp⟩ := Method.receiver (arg := .none) (cls := ringName)
    (a := a) (m := m) trivial (by omega)
  exact eval_read (Eval.member (Eval.dereference (Eval.cast (Eval.var ht)
    (by decide) hp) inside.designate) member) (Method.slot slot) (by simp)

/-- Non-vacuity for each count in the projected view. This small memory
witness only supplies the observed field, without invoking a constructor. -/
theorem exampleInput (n : Nat) :
    ∃ m a b, Receiver m a b ringName ∧ Word m b sizeId n ∧ m.blocks.size + 1 ≤ 2^31 := by
  let member : Member := ⟨sizeId,false,some ⟨2,0⟩,8⟩
  let b : Block := {
    storage := .auto, ty := some (.record ringName), size := 1,
    fill := .uninit, cells := ∅, fields := [member], recordBytes := 32 }
  let c : Block := {
    storage := .auto, ty := some .ulong, size := 1,
    fill := .num n, cells := ∅, position := some (1,8) }
  let m : Memory := { blocks := #[none,some b,some c] }
  exact ⟨m,⟨1,0⟩,b,⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨member,⟨2,0⟩,c,0,rfl,rfl,by decide,rfl,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rfl⟩,
    by change 4 ≤ 2^31; decide⟩

end App
