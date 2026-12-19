import Theseus.Library.IntList.Push
import Theseus.Library.IntList.PushResult
import Theseus.Library.IntList.Reverse
import Theseus.Library.IntList.Clear
import Theseus.Library.IntList.Effects

/-! Lift each linked body into the same quantified Iris invocation.
Successful pop updates the caller's cell and exchanges the representation
at the resulting store. Empty pop preserves the original cell. -/
noncomputable section
namespace Theseus.Library.IntList
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m out : Memory} {s : Site} {xs : List Node} {n : Node}
  {action : Action} {a : Addr} {g : Nat} {old : Int} {b : Block} {γ : GName}
  {k : Code} {vs : Stack} {state : State}

private theorem lift (guard : Guarded m)
    (path : To p state (.live k (action.result xs :: vs) out))
    (ready : Ready out s (action.next m xs)) (effect : Effect m out s xs action)
    (transfer : heap γ m ∗ representation γ s xs ∗ action.input γ ⊢
      |==> (heap γ out ∗ representation γ s (action.next m xs) ∗ action.output γ xs)) :
    Rule γ p state m iprop(concrete.own γ s xs ∗ action.input γ) k vs
      (post concrete γ m s xs action) := by
  refine Rule.lift (exit := .value (action.result xs)) (out := out) path ?_
  dsimp only [post,concrete]
  iintro H
  imod transfer $$ H with ⟨W,R,X⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,ready.live (effect.dead 0 guard),effect⟩

private theorem ordinary (h : Ready m s xs) (guard : Guarded m)
    (path : To p state (.live k (action.result xs :: vs) out))
    (ready : Ready out s (action.next m xs)) (effect : Effect m out s xs action)
    (same : ∀ j, j < m.blocks.size → ¬footprint s xs j → out.blocks[j]? = m.blocks[j]?)
    (keep : action.output γ xs = action.input γ) :
    Rule γ p state m iprop(concrete.own γ s xs ∗ action.input γ) k vs
      (post concrete γ m s xs action) := by
  refine lift guard path ready effect ?_
  rw [keep]
  iintro ⟨W,R,X⟩
  imod representation.exchange h.layout ready (fun _ => Action.source) same $$ [$W $R] with ⟨W,R⟩
  imodintro
  iframe

private theorem simple (h : Ready m s xs) (guard : Guarded m)
    (path : To p state (.live k (action.result xs :: vs) out))
    (ready : Ready out s (action.next m xs)) (effect : Effect m out s xs action)
    (noExtra : ∀ j, ¬action.extra j) (keep : action.output γ xs = action.input γ) :
    Rule γ p state m iprop(concrete.own γ s xs ∗ action.input γ) k vs
      (post concrete γ m s xs action) :=
  ordinary h guard path ready effect (fun j lt away => effect.same _ lt away (noExtra j)) keep

private theorem transfer_pop (h : Ready m s (n::xs))
    (slot : Slot m a b g .int .live (.num old)) (away : ¬footprint s (n::xs) a.block) :
    heap γ m ∗ representation γ s (n::xs) ∗ integer γ a g old ⊢
      |==> (heap γ (popped (put m a b (.num n.value)) s n xs) ∗
        representation γ s xs ∗ integer γ a g n.value) := by
  let mid := put m a b (.num n.value)
  have ready : Ready mid s (n::xs) := h.output away _
  have stay : ∀ j, inside xs j → inside (n::xs) j ∨ mid.blocks.size ≤ j :=
    fun _ mem => .inl (inside_cons.mpr (.inr mem))
  have same : ∀ j, j < mid.blocks.size → ¬footprint s (n::xs) j →
      (popped mid s n xs).blocks[j]? = mid.blocks[j]? :=
    fun _ lt outside => popped.same lt (by rintro rfl; exact outside (.inl s.ownsField))
      (fun own => outside (.inr (inside_cons.mpr (.inl own))))
  iintro ⟨W,R,X⟩
  imod Indexed.write slot (w := .num n.value) trivial $$ [$W $X] with ⟨W,X⟩
  imod representation.exchange ready.layout ready.popped stay same $$ [$W $R] with ⟨W,R⟩
  imodintro
  iframe

theorem invoke_spec (link : Header.Linked library p) : Invoke p concrete := by
  intro action γ m s xs k vs ord live valid room i order stack hd
  change Layout m s xs ∧ Guarded m ∧ m.constantFloor = none at live
  obtain ⟨layout,guard,_⟩ := live
  have read : heap γ m ∗ (concrete.own γ s xs ∗ action.input γ) ⊢ ⌜Ready m s xs⌝ := by
    dsimp only [concrete]
    iintro ⟨W,R,-⟩
    iapply representation.ready layout $$ [$W $R]
  apply Rule.inspect read
  intro h
  cases action with
  | empty =>
    exact simple h guard (empty link h guard hd (ord m _) room)
      (h.pad 1) empty_effect (fun _ e => e) rfl
  | push x =>
    exact simple h guard (push link h hd (ord m _) room)
      h.pushed h.push_effect (fun _ e => e) rfl
  | clear =>
    have budget : m.blocks.size+1+xs.length ≤ 2^31 := by
      simp only [Action.cost] at room; omega
    exact simple h guard (clear link h (.inl rfl) guard hd (ord m _) budget)
      h.cleared h.clear_effect (fun _ e => e) rfl
  | reverse =>
    have budget : m.blocks.size+2+xs.length ≤ 2^31 := by
      simp only [Action.cost] at room; omega
    exact simple h guard (reverse link h guard hd (ord m _) budget)
      h.reverse h.reverse_effect (fun _ e => e) rfl
  | pop a g old =>
    have slot : heap γ m ∗ (concrete.own γ s xs ∗ (Action.pop a g old).input γ) ⊢
        ⌜∃ b, Slot m a b g .int .live (.num old)⌝ := by
      dsimp only [Action.input,integer]
      iintro ⟨W,-,X⟩
      iapply Indexed.agreement $$ [$W $X]
    apply Rule.inspect slot
    rintro ⟨b,cell⟩
    cases xs with
    | nil =>
      exact ordinary h guard (pop_empty link h guard hd (ord m _) room ⟨_,cell.element⟩)
        (h.pad 1) pop_empty_effect (fun _ lt _ => Object.holes_at lt 1) rfl
    | cons n xs =>
      exact lift guard (pop_success link h guard hd (ord m _) room cell valid)
        (h.output valid _).popped (h.pop_effect cell valid) (transfer_pop h cell valid)

end Theseus.Library.IntList
