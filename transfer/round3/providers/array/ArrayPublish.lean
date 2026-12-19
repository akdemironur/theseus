import ArrayInitialise

noncomputable section
namespace Transfer.Array
open Theseus Theseus.Framework Theseus.Framework.Automatic Theseus.Library
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {i : Info}
namespace Fresh
variable (f : Fresh)

def returned := Method.padded (f.storage f.complete) 1

def scheduled := Memory.schedule f.named f.loc shape.dtor

def after : Memory :=
  ⟨((f.bs.push (some ((site f.item).header .live))).push (some f.complete)).push none,
    f.scheduled :: f.rest⟩

/-- Registration changes the fully initialized header to live and schedules cleanup. -/
theorem publish : f.returned.onExit shape.dtor (.loc f.loc) = f.after := by
  have present : f.returned.blocks[f.loc.block]? = some (some f.header) := by
    simp only [returned,Method.padded,Object.holes,storage,loc,OneField.Site.loc,site,item,
      _root_.Array.getElem?_push,_root_.Array.size_push]
    repeat' first | rfl | omega | split
  simp only [Memory.onExit,show f.returned.scopes = f.named :: f.rest from rfl,Memory.markLive,present]
  change Memory.mk (f.returned.blocks.setIfInBounds f.bs.size (some ((site f.item).header .live)))
    (f.scheduled :: f.rest) = _
  simp [returned,Method.padded,Object.holes,storage,after,_root_.Array.setIfInBounds,_root_.Array.set_push,
    Nat.add_assoc]

theorem image : Image f.after f.item zeros := by
  refine ⟨f.nz,?_,?_,?_,?_,f.rt⟩
  case refine_3 | refine_4 =>
    simp only [zeros,Std.TreeMap.getD_filter',second,first,Std.TreeMap.getElem?_insert]
    rfl
  all_goals
    simp only [after,item,_root_.Array.getElem?_push,_root_.Array.size_push]
    repeat' first | rfl | omega | split

theorem run (link : Header.Linked library p) (ty : i.ty = .record shape.name) :
    Exec p (.seq [.decl f.binding (.construct i shape.ctor [])]) f.before f.after := by
  intro k vs
  refine f.start.trans ((f.launch link ty).trans ((f.body _ _).trans ?_))
  refine To.step (u := .live (.leave :: .barrier :: .drop :: f.resumeAt i k)
    (.unit :: vs) (f.active f.complete)) rfl rfl ?_
  refine (Method.leave (cls := shape.name) (a := f.loc) (arg := .none)
    (m := f.storage f.complete)).trans ?_
  refine To.step (u := .live (.drop :: f.resumeAt i k) (.unit :: vs) f.returned) rfl rfl ?_
  refine To.step (u := .live (f.resumeAt i k) vs f.returned) rfl rfl ?_
  refine (To.register shape.dtor (.loc f.loc)).trans ?_
  rw [f.publish]
  refine Segment.one ?_ rfl
  have phase : f.after.phaseAt f.loc.block = some .live := by
    change f.after.phaseAt f.item.root = _
    simp [Memory.phaseAt,f.image.nz,f.image.root]
    rfl
  have same : (Value.loc f.loc == Value.loc f.loc) = true := by
    change ((f.bs.size == f.bs.size) && true) = true
    simp
  change [finishLocal i f.binding f.loc k (.loc f.loc :: vs) f.after] = _
  simp only [finishLocal,pop,Theseus.checked,phase,same,binding,Bind.bind,Except.bind]
  rfl

theorem preserve (j : Nat) (lt : j < f.bs.size) : f.after.blocks[j]? = f.bs[j]? := by
  simp only [after,_root_.Array.getElem?_push,_root_.Array.size_push]
  repeat' first | rfl | omega | split

theorem patch : Patch book.book [] [f.item] f.before f.after 3 := by
  refine ⟨?_,by simp [after,before,Nat.add_assoc],fun j lt _ => f.preserve j lt,?_,?_⟩
  · intro a mem
    obtain rfl := List.mem_singleton.mp mem
    exact (show Ready f.after f.item from
      ⟨(f.preserve 0 (Nat.pos_of_ne_zero f.nz)).trans f.zero,initialDomain,zeros,f.image⟩)
  · rintro _ ⟨_,mem,_⟩
    cases mem
  · intro j b lo alive
    refine ⟨f.item,.head _,owned.mpr ?_⟩
    change f.bs.size ≤ j at lo
    change j = f.bs.size ∨ j = f.bs.size + 1
    simp only [after,_root_.Array.getElem?_push,_root_.Array.size_push] at alive
    split at alive
    · cases alive
    split at alive
    · omega
    split at alive
    · omega
    have := (_root_.Array.getElem?_eq_some_iff.mp alive).choose
    omega

end Fresh

theorem defaultCtor (link : Header.Linked library p) : Class.DefaultCtor p view := by
  constructor
  intro i n id ty room m sc rest γ k scopes size zero rt keep _
  subst n
  have runtime : Object.Runtime (sc :: rest) := by rw [← scopes]; exact rt
  let f : Fresh := ⟨m.blocks,id,sc,rest,zero,room,runtime⟩
  have eq : f.before = m := by simp only [Fresh.before,f,← scopes]
  have step := f.run link ty k []
  have patch := f.patch
  have gain := heap.exchange (γ := γ) (xs := []) (W := fun _ => False) (m := f.before)
    (by intro k e _ h; cases h) (unique f.item) f.image.valid
    (fun _ mem => .inr (by
      have pos := (owned (a := f.item)).mp (source mem)
      simp only [Fresh.item] at pos
      change f.bs.size ≤ _
      omega))
    (fun j lt _ => f.preserve j lt) f.image.runtime
  rw [eq] at step patch gain
  refine Rule.lift (exit := .fall) (out := f.after) step ?_
  simp only [tickets,Fresh.item,f] at gain
  iintro H
  imod gain $$ H with ⟨W,T⟩
  imodintro
  iframe W
  isplitl []
  · ipureintro
    have registered : f.scheduled = book.extend f.item sc := by
      simp only [Fresh.scheduled,Memory.schedule,Fresh.named,Fresh.loc,OneField.Site.loc,
        site,Fresh.item,f,List.erase_cons_head,keep]
      rfl
    exact ⟨rfl,rfl,congrArg (· :: rest) registered,f.image.runtime,patch⟩
  simp only [Table.bundle,Class.table,view]
  iframe

end Transfer.Array
