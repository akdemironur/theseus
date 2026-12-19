import Theseus.Applications.ChainPop

/-! Split the caller's writable cell from the node footprint, then
    reassemble ownership at the operation's common continuation. -/
noncomputable section
namespace Theseus.Applications.Nodes
open Framework Library Library.IntList Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem pop {p : Program} (linked : Header.Linked library p) (a : Addr) (g : Nat) (old : Int) :
    Offers p (.pop a g old) := by
  intro γ m s xs k vs ordinary live away room i order args given
  have layout : Layout m s xs := live.1
  have see : heap γ m ∗ (concrete.own γ s xs ∗ (IntList.Action.pop a g old).input γ) ⊢
      ⌜Ready m s xs⌝ := by
    dsimp only [concrete]
    iintro ⟨W,P,-⟩
    iapply representation.ready layout $$ [$W $P]
  have observe : heap γ m ∗ (concrete.own γ s xs ∗ (IntList.Action.pop a g old).input γ) ⊢
      ⌜∃ b, Slot m a b g .int .live (.num old)⌝ := by
    dsimp only [IntList.Action.input,integer]
    iintro ⟨W,-,X⟩
    iapply Indexed.agreement $$ [$W $X]
  apply Rule.inspect see
  intro ready
  apply Rule.inspect observe
  rintro ⟨b,cell⟩
  cases xs with
  | nil =>
    apply Rule.lift (exit := .value (boolean false)) (out := Method.padded m 1)
      (noItem linked ready live.2.1 given (ordinary m _) room ⟨_,cell.element⟩)
    have after := ready.pad 1
    have move := representation.exchange (γ := γ) layout after (fun _ bad => (inside_nil bad).elim)
      (fun _ lt _ => Object.holes_at lt 1)
    dsimp only [post,concrete,IntList.Action.input,IntList.Action.output,IntList.Action.next,
      List.tail,values,List.map,List.headD,integer]
    iintro ⟨W,R,X⟩
    imod move $$ [$W $R] with ⟨W,R⟩
    imodintro
    iframe
    ipureintro
    exact ⟨rfl,rfl,after.live (Object.holes_at (Nat.pos_of_ne_zero live.2.1.nz) 1 |>.trans live.2.1),
      pop_empty_effect⟩
  | cons n ys =>
    apply Rule.lift (exit := .value (boolean true)) (out := popped (put m a b (.num n.value)) s n ys)
      (takeItem linked ready live.2.1 given (ordinary m _) room cell away)
    let mid := put m a b (.num n.value)
    have updated : Ready mid s (n::ys) := ready.output away _
    have preserve : ∀ j, j < mid.blocks.size → ¬footprint s (n::ys) j →
        (popped mid s n ys).blocks[j]? = mid.blocks[j]? := by
      intro j lt outside
      exact popped.same lt (by rintro rfl; exact outside (.inl s.ownsField))
        (fun own => outside (.inr (inside_cons.mpr (.inl own))))
    have move := representation.exchange (γ := γ) updated.layout updated.popped
      (fun _ mem => .inl (inside_cons.mpr (.inr mem))) preserve
    have spec := ready.pop_effect cell away
    dsimp only [post,concrete,IntList.Action.input,IntList.Action.output,IntList.Action.next,
      List.tail,values,List.map,List.headD,integer]
    iintro ⟨W,R,X⟩
    imod Indexed.write cell (w := .num n.value) trivial $$ [$W $X] with ⟨W,X⟩
    imod move $$ [$W $R] with ⟨W,R⟩
    imodintro
    iframe
    ipureintro
    exact ⟨rfl,rfl,updated.popped.live (spec.dead 0 live.2.1),spec⟩

end Theseus.Applications.Nodes
