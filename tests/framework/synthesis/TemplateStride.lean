import TemplateFacts
import PropagationStride

/-! Parameterize the physical obligations of PropagationStride by the numeric
    relation and its checked interface. Both routes use the same local effects. -/
namespace Theseus.Tests.Templates.Stride
open Framework Framework.VC Framework.Propagation PropagationCases StrideSource
open Logic Logic.Indexed

open PropagationStride
variable {d : Domain} {m : Memory} {k : Code} {vs : Stack}

def annotated (arm : Facts .stride) (d : Domain) (m : Memory) : Plan Point Int where
  valid a _ := a.size = length d ∧ arm.valid a
  footprint a u := At d (value d a) u ∧ Frame d m u
  rank := rank
  slots _ := 0
  value _ := answer d
  tested a u flag v := flag = decide (value d a < d.limit) ∧ v = u
  move a u _ b w := b = move (profile .stride) a ∧ At d (value d b) w ∧ Frame d u w

theorem loop (arm : Facts .stride) (h : At d d.initial m) (room : m.blocks.size ≤ 2^31)
    (phase : Object.Ordinary k) :
    Traversal program strideSite.statement m k vs (answer d) 0
      (At d) (fun _ => Frame d m) := by
  refine Plan.run (test := test) (step := PropagationStride.step) strideSite (annotated arm d m)
    (start (length d)) rfl phase ⟨rfl,arm.init _⟩
    ⟨by simpa [value,start] using h,⟨Changes.refl _ _,fun _ _ _ v => v⟩⟩ rfl rfl room
    ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ _ _ => rfl) ?_ ?_ ?_ ?_
  · intro a u current
    exact ⟨_,_,⟨rfl,rfl⟩,inspect current.owns.1⟩
  · intro a u v current
    obtain ⟨test,rfl⟩ := current.checked
    obtain ⟨out,run,next,frame⟩ := add current.owns.1 (safe (of_decide_eq_true test.symm))
    refine ⟨move (profile .stride) a,out,run,rfl,?_,frame⟩
    have eq : value d (move (profile .stride) a) = value d a + 3 := by
      change d.initial + ((a.x+3 : Nat) : Int) = d.initial + (a.x : Int) + 3
      omega
    rw [eq]; exact next
  · intro a u v b w info
    obtain ⟨rfl,_⟩ := info.change
    exact ⟨info.holds.1,(arm.step info.holds.2
      (guard info.holds.1 (of_decide_eq_true info.checked.1.symm))).1⟩
  · intro a u v b w info
    exact ⟨info.change.2.1,info.owns.2.write.trans info.change.2.2.write,fun j e ne entry =>
      info.change.2.2.others j e ne (info.owns.2.others j e ne entry)⟩
  · intro a u v b w info
    obtain ⟨rfl,_⟩ := info.change
    exact (arm.step info.holds.2 (guard info.holds.1 (of_decide_eq_true info.checked.1.symm))).2
  · intro _ _ _ _ _ info
    exact info.change.2.2.write.size
  · intro a u v info
    obtain ⟨stop,rfl⟩ := info.checked
    have limit : a.size = length d := info.holds.1
    have stride : a.x = 3*a.tick := (arm.read info.holds.2).stride
    have done : allowed (profile .stride) a .exhausted := by
      have g := of_decide_eq_false stop.symm
      change a.size ≤ a.x
      unfold length at limit
      unfold value at g
      omega
    have cap : a.x < a.size + 3 := (arm.stop info.holds.2 done).2.1
    have lower := (arm.stop info.holds.2 done).1
    have result : value d a = answer d := by unfold value answer; omega
    change At d (answer d) v
    exact result ▸ (show At d (value d a) v from info.owns.1)
  · intro a u v info
    exact info.checked.2.symm ▸ info.owns.2
  · intro a u v info
    exact congrArg (fun m : Memory => m.blocks.size) info.checked.2

noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)

def Goal : Prop := ∀ {m : Memory} {d : Domain} {k : Code} {vs : Stack}
    (γ : GName)
    (_current : m.lookup "d0" = .ok (.loc d.cursor)) (_target : m.lookup "d1" = .ok (.loc d.target))
    (_room : m.blocks.size ≤ 2^31) (_phase : Object.Ordinary k),
    Rule γ program (.live (.exec strideSite.statement :: k) vs m)
      m (owns γ d d.initial) k vs (fun e out word =>
        iprop(⌜e = .fall ∧ word = [] ∧ Frame d m out⌝ ∗ owns γ d (answer d)))

theorem rule (arm : Facts .stride) : Goal := by
  intro m d k vs γ current target room phase
  have read : heap γ m ∗ owns γ d d.initial ⊢ ⌜At d d.initial m⌝ := by
    unfold owns
    iintro ⟨W,C,T⟩
    ihave %left := Indexed.agreement $$ [$W $C]
    ihave %right := Indexed.agreement $$ [$W $T]
    ipureintro
    exact ⟨current,target,left,right⟩
  apply Rule.inspect read
  intro h
  obtain ⟨out,last,frame,_,_,run⟩ := loop (vs := vs) arm h room phase
  refine Rule.lift (out := out) (exit := .fall) run ?_
  have update : heap γ m ∗ integer γ d.cursor d.generation d.initial ⊢ |==>
      (heap γ out ∗ integer γ d.cursor d.generation (answer d)) :=
    inventory.update frame.others (.element last.cursor.choose_spec)
  unfold owns
  iintro ⟨W,C,T⟩
  imod update $$ [$W $C] with ⟨W,C⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,frame⟩
end

theorem template : Goal := rule (direct _)
theorem automatic (mode : Propagation.Method) : Goal := rule (inferred _ mode)

#print axioms template
#print axioms automatic
end Theseus.Tests.Templates.Stride
