import Theseus.Library.Ring.CountRules
import Theseus.Library.Ring.Increment

/-! A private method contract for push_back when the incoming count
is strictly below capacity. It updates only the size ticket. -/
noncomputable section
namespace Theseus.Library.Ring.Counts
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {s : Counts} {m out : Memory} {n cap : Nat} {p : Program}
  {γ : GName} {d : Nat} {W : Nat → Prop}

theorem stable (h : s.live m) (step : Changes m out d W) : s.live out := by
  obtain ⟨b,l⟩ := h
  have r := l.receiver
  obtain ⟨cells,hb⟩ := step.shape _ _ r.present
  exact ⟨{b with cells},⟨{r with present := hb, runtime := step.runtime r.runtime},
    l.self,l.used,l.limit⟩⟩

theorem used_slot {X : GName → Assertion} :
    heap γ m ∗ s.own γ (n,cap) ∗ X γ ⊢
      ⌜∃ b, Slot m s.used b s.usedGen .ulong .live (.num n)⌝ := by
  unfold own
  iintro ⟨W,⟨N,-⟩,-⟩
  iapply Indexed.agreement $$ [$W $N]

theorem increment_back_spec (link : Header.Linked library p)
    (available : n < cap) (limit : cap < 2^64) (X : GName → Assertion) :
    Indexed.Method p incrementBackName s.view [] (n,cap) (n+1,cap) .unit 1
      (fun j => j = s.used.block) X X := by
  intro γ i k vs m order stack hd phase live space
  apply Rule.inspect (used_slot (s := s) (n := n) (cap := cap) (X := X))
  rintro ⟨c,slot⟩
  obtain ⟨b,h⟩ := (show s.live m from live)
  let mid := put m s.used c (.num (n+1 : Nat))
  let out := Method.padded mid 1
  have change : Changes m out 1 (fun j => j = s.used.block) :=
    (Changes.write (W := fun j => j = s.used.block) slot _ rfl).trans (Changes.holes mid 1 _)
  refine Rule.lift (out := out) (exit := .value .unit)
    (increment_back link h.receiver h.used slot available limit hd phase space) ?_
  simp only [View.result,view,own]
  iintro ⟨W,⟨N,C⟩,F⟩
  imod Indexed.write (w := .num (n+1 : Nat)) slot trivial $$ [$W $N] with ⟨W,N⟩
  imodintro
  iframe N C F
  isplitl [W]
  · iapply heap.transport _ (change.runtime h.receiver.runtime) $$ W
    intro j b hb
    exact (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose 1).trans hb
  ipureintro
  exact ⟨trivial,trivial,stable live change,change⟩

end Theseus.Library.Ring.Counts
