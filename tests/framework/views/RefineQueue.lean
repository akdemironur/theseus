import Theseus.Framework.Refinement
import Theseus.Framework.Wrapped
import Theseus.Library.Queue.Implementation
import Theseus.Library.Queue.Links

/-! An output reference participates in the queue transition. Empty pops
leave it intact. Destruction returns the original borrow with an unknown
layout of spare elements. Only the former relation is functional. -/
noncomputable section
namespace Theseus.Tests.RefineQueue
open Framework Framework.Refinement Library Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {V : Queue.View} {s : Queue.Site} {a : Addr} {g h n : Nat}
  {p : Program} {γ : GName} {k : Code} {vs stack : Stack} {i : Info}
  {order : List Nat} {m : Memory} {xs : List Int} {old : Int}

abbrev StateWithOutput := List Int × Int

def pair (V : Queue.View) (s : Queue.Site) (g n : Nat) (a : Addr) (h : Nat) :
    Model StateWithOutput :=
  ⟨fun m _ => V.live s n m, fun γ x => iprop(V.own s g n γ x.1 ∗ integer γ a h x.2)⟩

def pops (x y : StateWithOutput) : Prop :=
  y.1 = x.1.tail ∧ y.2 = Queue.popped x.1 x.2

def pop (V : Queue.View) (s : Queue.Site) (g n : Nat) (a : Addr) (h : Nat) :
    Operation StateWithOutput StateWithOutput where
  input := pair V s g n a h
  output := pair V s g n a h
  relates := pops
  reply x _ := .value (boolean (!x.1.isEmpty))
  word _ _ := []
  charge _ := 1
  phases _ _ := [⟨s.root,some .live,some .live⟩]
  effect x _ m out := Changes m out 1 (Queue.popWrites s a x.1)

def popPlan : Operation.Synthesis pops where
  choose x := (x.1.tail, Queue.popped x.1 x.2)
  sound _ := ⟨rfl,rfl⟩
  unique := by
    intro x y z left right
    exact Prod.ext (left.1.trans right.1.symm) (left.2.trans right.2.symm)

theorem checkPop (spec : Queue.Pop p V) (outside : s.outside a)
    (hd : gather order stack = ([.ptr s.loc,.loc a],vs)) (ok : Object.Ordinary k)
    (live : V.live s n m) (room : m.blocks.size + 1 ≤ 2^31) :
    (pop V s g n a h).Checked γ p (.live (.invoke i Queue.popName order :: k) stack m)
      m (xs,old) k vs := by
  refine Operation.check (y := popPlan.choose (xs,old)) live
    (spec s g n xs a h old outside γ i k vs m order stack hd ok live room) ?_
  rintro e out w ⟨ret,word,after,changes⟩
  refine ⟨popPlan.sound _,ret,word,changes.size,after,?_,changes⟩
  intro t mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨V.active live,V.active after⟩

/-- Synthesis gives the full public method contract, including the
written reference, stack, word and exact cost. -/
theorem popRule (spec : Queue.Pop p V) : Queue.Pop p V := by
  intro s g n xs a h old outside γ i k vs m order stack hd ok live room
  have checked := checkPop (γ := γ) (g := g) (h := h) (i := i) (xs := xs) (old := old)
    spec outside hd ok live room
  refine (checked.synthesize popPlan).consequence .rfl ?_
  intro e out w
  unfold Operation.result Indexed.View.result
  dsimp only [pop,pair,popPlan,Queue.View.obj,Queue.output]
  iintro ⟨%f,H⟩
  isplitr [H]
  · ipureintro
    exact ⟨f.result,f.events,f.valid,f.physical⟩
  · iexact H

def cleanup (V : Queue.View) (s : Queue.Site) (g n : Nat) :
    Operation (List Int) (List Int) where
  input := ⟨fun m _ => V.live s n m, V.own s g n⟩
  output := ⟨fun out _ => Range out s.base n, fun γ cells => slice γ s.base g cells⟩
  relates _ cells := cells.length = n
  reply _ _ := .fall
  word _ _ := []
  charge _ := 0
  phases _ _ := [⟨s.root,some .live,none⟩]
  effect _ _ := Queue.Destroyed s

theorem checkCleanup (spec : Queue.Destroy p V) (live : V.live s n m) :
    (cleanup V s g n).Checked γ p (.live (.destroy "" (.loc s.loc) :: k) vs m)
      m xs k vs := by
  refine ⟨live,(spec s γ g n xs m k vs live).consequence .rfl ?_⟩
  intro e out w
  unfold Operation.possible Operation.result
  dsimp only [cleanup]
  iintro ⟨%cells,%facts,H⟩
  obtain ⟨ret,word,dead,len,range⟩ := facts
  iexists cells
  isplitr [H]
  · ipureintro
    refine ⟨len,ret,word,dead.size,range,?_,dead⟩
    intro t mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨V.active live,dead.retired s.root ⟨Nat.le_refl _,Nat.le_add_right ..⟩⟩
  · iexact H

theorem cleanupRule (spec : Queue.Destroy p V) : Queue.Destroy p V := by
  intro s γ g n xs m k vs live
  apply (checkCleanup (γ := γ) (g := g) (xs := xs) (k := k) (vs := vs) spec live).escape
  intro cells e out w f
  dsimp only [cleanup]
  iintro H
  iexists cells
  isplitr [H]
  · ipureintro
    exact ⟨f.result,f.events,f.physical,f.accepted,f.valid⟩
  · iexact H

/-- The allocation key is held once, by the caller, even after the
queue gives back the writable slice. -/
theorem reclaim (spec : Queue.Destroy p V) (live : V.live s n m) (kind : Storage) (len : Nat) :
    Rule γ p (.live (.destroy "" (.loc s.loc) :: k) vs m) m
      iprop(V.own s g n γ xs ∗ owner γ s.base.block kind .int len) k vs
      (fun e out w => iprop((∃ cells : List Int,
        ⌜e = .fall ∧ w = [] ∧ Queue.Destroyed s m out ∧ cells.length = n ∧ Range out s.base n⌝ ∗
        slice γ s.base g cells) ∗ owner γ s.base.block kind .int len)) :=
  (cleanupRule spec s γ g n xs m k vs live).frame _

theorem noSynthesis : ¬ Nonempty (Operation.Synthesis (cleanup V s g 1).relates) := by
  rintro ⟨plan⟩
  have bad := plan.unique (x := []) (a := [1]) (b := [2]) rfl rfl
  contradiction

theorem receiverConflict : ¬s.outside s.loc := by
  unfold Queue.Site.outside Queue.Site.loc
  simp

/-- Same block as the buffer is allowed by the address test. Access to
the particular element still needs the caller's separate cell. -/
theorem sameBuffer (live : V.live s n m) : s.outside s.base :=
  Or.inl (V.borrowed live)

theorem linked (link : Header.Linked Queue.library p) :
    Queue.Pop p Wrapped.view ∧ Queue.Destroy p Wrapped.view := by
  have spec : Queue.Spec p Wrapped.view := by
    rw [Wrapped.view_eq]
    exact Queue.implementation link
  exact ⟨popRule spec.pop, cleanupRule spec.destroy⟩

example : Queue.Pop Queue.clientA Wrapped.view := (linked Queue.linkA).1
example : Queue.Destroy Queue.clientB Wrapped.view := (linked Queue.linkB).2
end Theseus.Tests.RefineQueue
