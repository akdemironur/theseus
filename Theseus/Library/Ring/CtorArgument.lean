import Theseus.Library.Ring.Automatic
import Theseus.Library.Ring.CtorSource
import Theseus.Logic.CtorArguments

/-! Reserve the named destination and materialize the by-value default
argument in the enclosing full expression. The other arguments are
stable in either order before and after this allocation. -/
namespace Theseus.Library.Ring.Fresh
open Logic Logic.Indexed

variable (f : Fresh)

def named : Scope := {names := [(f.id,f.site.loc)],owned := [f.bs.size]}

def reserved : Block :=
  {storage := .auto,size := 1,ty := some (.record ringName),fill := .uninit,cells := ∅,
   phase := .reserved,localDecl := some f.id}

def destination : Memory :=
  ⟨f.bs.push (some f.reserved),f.named :: f.sc :: f.rest⟩

def temporary (phase : Phase) : Block :=
  {storage := .auto,phase,ty := some (.record popperName),size := 1,fill := .uninit,
   cells := ∅,recordBytes := 1,zeroed := true}

def pending : Scope := {f.named with owned := [f.bs.size+1,f.bs.size]}

def registered : Scope := {f.pending with exits := [("",.loc (f.atSlot 1))]}

def tempStarted : Memory :=
  ⟨f.destination.blocks.push (some (temporary .constructing)),f.pending :: f.sc :: f.rest⟩

def tempReady : Memory :=
  ⟨f.destination.blocks.push (some (temporary .live)),f.registered :: f.sc :: f.rest⟩

variable {f} {p : Program} {n : Nat} {k : Code} {vs : Stack}

theorem before_bound (r : Range f.before f.base n) : f.base.block < f.bs.size := by
  obtain ⟨_,h,_⟩ := r.allocated
  exact (Array.getElem?_eq_some_iff.mp h).choose

theorem nz (r : Range f.before f.base n) : f.bs.size ≠ 0 :=
  Nat.ne_of_gt (Nat.zero_lt_of_lt (before_bound r))

theorem reserve (budget : f.bs.size + 10 ≤ 2^31) :
    f.before.enter.reserveLocal f.binding = .ok (f.destination,f.site.loc) := by
  have limit : ¬ f.before.enter.blocks.size ≥ 2^31 := by change ¬ f.bs.size ≥ 2^31; omega
  simp [Memory.reserveLocal,binding,Memory.reserve,limit,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

theorem destination_ambient (r : Range f.before f.base n) : f.Ambient f.destination := by
  refine ⟨?_,?_,r.runtime⟩
  · intro j lt
    simp only [destination,Array.getElem?_push]
    repeat' first | rfl | omega | split
  · intro name ne
    simp [Memory.lookup,destination,named,List.findSome?,List.lookup,before,
      beq_eq_false_iff_ne.mpr ne]

theorem ready_ambient (r : Range f.before f.base n) : f.Ambient f.tempReady := by
  refine ⟨?_,(destination_ambient r).lookup,r.runtime⟩
  intro j lt
  simp only [tempReady,destination,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

theorem reserveTemp (budget : f.bs.size + 10 ≤ 2^31) :
    f.destination.beginRecord [] (some (.record popperName)) p.records none none true none =
      .ok (f.tempStarted,.loc (f.atSlot 1)) := by
  have empty : Memory.layout p.records (p.records.length+1) [] = .ok ⟨1,1,[]⟩ := rfl
  have bound : ¬ f.bs.size+1 ≥ 2^31 := by omega
  simp [Memory.beginRecord,Memory.retainedMember?,Memory.record,Memory.reserve,Memory.storageAt,
    destination,bound,empty,Array.getElem_push,Array.setIfInBounds,Array.set_push,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨rfl,rfl⟩

theorem registerTemp :
    f.tempStarted.onExit "" (.loc (f.atSlot 1)) = f.tempReady := by
  simp [Memory.schedule,show (Phase.constructing == Phase.constructing) = true by rfl,
    Memory.onExit,tempStarted,Memory.markLive,destination,atSlot,temporary,
    pending,named,Array.getElem_push,Array.setIfInBounds,Array.set_push]
  rfl'

def defaultInfo : Info :=
  ⟨.record popperName,.prvalue,"third_party/ring-span-lite/include/nonstd/ring_span.hpp:502:27"⟩

private theorem launchDefault (link : Header.Linked library p) (budget : f.bs.size + 10 ≤ 2^31)
    (tail : CtorSite k) :
    launchCtor p defaultInfo "" [] k vs f.destination true =
      .live (.register "" (.loc (f.atSlot 1)) :: k) vs f.tempStarted := by
  simp only [launchCtor,show replacementSite k = none by cases tail <;> rfl,constructObject,
    show defaultInfo.ty = .record popperName by rfl,Source.popper_def link,
    show directResult? k = none by cases tail <;> rfl,
    show constructionSite k = k by cases tail <;> rfl,
    show inheritedZero f.destination k = .ok false by cases tail <;> rfl,
    show recordDestination f.destination k = .ok none by cases tail <;> rfl,
    show arrayDestination k = none by cases tail <;> rfl,
    show baseDestination k = none by cases tail <;> rfl,Source.popperRecord,
    Bind.bind,Except.bind,Bool.true_or,reserveTemp budget]
  rfl

theorem default_argument (link : Header.Linked library p) (budget : f.bs.size + 10 ≤ 2^31)
    (tail : CtorSite k) :
    To p (.live (.eval defaultArg :: k) vs f.destination)
      (.live k (.loc (f.atSlot 1) :: vs) f.tempReady) := by
  have first : To p (.live (.eval defaultArg :: k) vs f.destination)
      (.live (.valueConstruct defaultInfo "" :: k) vs f.destination) := by
    unfold defaultArg
    apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
    intro t h
    cases h with
    | construct => exact .refl
    | ctorOrder _ _ perm =>
      obtain rfl := List.perm_nil.mp perm
      exact .refl
  refine first.trans ?_
  refine Segment.lead (u := .live (.register "" (.loc (f.atSlot 1)) :: k) vs f.tempStarted)
    (congrArg (fun s => [s]) (launchDefault link budget tail)) rfl ?_
  refine (To.register _ _).trans ?_
  rw [registerTemp]
  exact .refl

end Theseus.Library.Ring.Fresh
