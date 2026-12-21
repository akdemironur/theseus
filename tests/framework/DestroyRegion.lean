import OwnerDestroy
import Shift
import Theseus.Framework.TransportBody

/-! Discharge closure from destructor entry to the open cut of OwnerCell.
    Each case uses the actual source successor and its field action.
    The original destructor segment supplies the endpoint independently. -/
namespace DestroyRegion
open Theseus Theseus.Logic Theseus.Library OwnerDestroy
open Theseus.Framework.Transport (Region Action Realization)
open CoreLife (outgoing)
open ShiftTest (b)

variable {dst : Program} {m : Memory} {u : Unique.Site} {q : Unique.Point} {k : Code} {vs : Stack}

private theorem endObjects (m : Memory) (u : Unique.Site) :
    Region b Pair.b dst k (.live [.endObject (.loc u.field),.endObject (.loc u.loc),.barrier]
      vs m) := by
  refine Region.one (b.action.endObject _ _ _ _ _ _ _ rfl)
    (u := .live [.endObject (.loc u.loc),.barrier] vs (m.finishDestruction (.loc u.field))) rfl ?_
  exact Region.one (b.action.endObject _ _ _ _ _ _ _ rfl) rfl (.barrier .cut)

/-- The member is scalar. Its implicit destructor has no child action,
    but ending its lifetime must still precede ending the receiver. -/
private theorem scalar (field : m.blocks[u.field.block]? = some (some (u.image q)))
    (nz : u.field.block ≠ 0) :
    Region b Pair.b dst k (.live [.destroy "" (.loc u.field),.endObject (.loc u.loc),.barrier]
      vs m) := by
  have due : missingReplacement m (.loc u.field) = none := by
    simp only [missingReplacement,field]
    rfl
  have implicit : m.implicitDestruction (.loc u.field) = .ok m := by
    simp only [Memory.implicitDestruction,Memory.storageAt,field,nz,↓reduceIte,
      Bind.bind,Except.bind]
    rfl
  refine Region.one (b.action.implicit _ _ _ _ _ _ _ rfl rfl)
    (u := .live [.destroyMembers (.loc u.field),.endObject (.loc u.loc),.barrier] vs m) ?_ ?_
  · change [autoDestroy Pair.b "" (.loc u.field) _ vs m] = _
    simp [autoDestroy,due,destroyObject,implicit]
  refine Region.one (b.action.destroyMembers _ _ _ _ _ _ _ rfl rfl (fun _ _ => rfl)) ?_
    (endObjects (vs := vs) m u)
  change [State.live (memberCode (.loc u.field) m ++ _) vs m] = _
  simp only [memberCode,Memory.memberActions,field]
  rfl

private theorem fieldAt (h : Ready m u q) :
    (after m u q).blocks[u.member]? = some (some (u.image q)) := by
  rw [after_old h.bound (fun eq => h.outside eq (.inr rfl))]
  simp only [during,OneField.ending,OneField.replace,cell,
    Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt h.before)]
  exact h.field.present

theorem order (h : Ready m u q) :
    memberCode (.loc u.loc) (after m u q) =
      [.destroy "" (.loc u.field),.endObject (.loc u.loc)] := by
  have root : (after m u q).blocks[u.root]? = some (some ((cell u).header .destroying)) :=
    (after_old (Nat.lt_trans h.before h.bound) (fun eq => h.outside eq (.inl rfl))).trans
      h.active.present
  have field := fieldAt h
  change (after m u q).blocks[(cell u).field.block]? = _ at field
  simp only [memberCode,Memory.memberActions,Unique.Site.loc,root,OneField.Site.header,
    Memory.fieldActions,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.filterMap_cons,List.filterMap_nil,Bind.bind,Option.bind,Pure.pure,field]
  rfl

private theorem teardown (h : Ready m u q) :
    Region b Pair.b dst k (.live [.destroyMembers (.loc u.loc),.barrier] vs (after m u q)) := by
  have field := fieldAt h
  refine Region.one (b.action.destroyMembers _ _ _ _ _ _ _ rfl rfl (fun _ _ => rfl)) ?_
    (scalar (vs := vs) (u := u) field (Nat.ne_of_gt (Nat.zero_lt_of_lt h.before)))
  change [State.live (memberCode (.loc u.loc) (after m u q) ++ [.barrier]) vs _] = _
  rw [order h]
  rfl

private theorem returnVoid (h : Ready m u q) :
    Region b Pair.b dst k
      (.live [.drop,.leave,.endCall dropB.call.key .void,.barrier,.drop,
         .destroyMembers (.loc u.loc),.barrier] (.unit :: vs)
        (localFrame u (dispose (during m u) q))) := by
  let home := Method.frame dropB.owner u.loc .none (dispose (during m u) q)
  refine Region.drop (Region.leave rfl ?_)
  refine Region.one (u := .live [.leave,.barrier,.drop,.destroyMembers (.loc u.loc),.barrier]
    (.unit :: vs) home) ⟨rfl,fun _ _ => rfl⟩ rfl ?_
  have none : home.actions = [] := by
    have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [home,Memory.actions,Method.frame,Method.scope,empty]
  refine Region.leave none ?_
  have released : home.leave = after m u q := Method.leave_eq
  rw [released]
  exact .barrier (.drop (teardown h))

/-- Both possible ownership states. Delete the allocated scalar before
    expiring the private receiver slot. A null pointer takes no ticket.
    Both barriers and the lexical member cleanup are in the checked code. -/
theorem tail (h : Ready m u q) (i : Info) (k : Code) (vs : Stack) :
    Region b Pair.b dst k
      (.live [.free i false,.drop,.leave,.endCall dropB.call.key .void,.barrier,.drop,
        .destroyMembers (.loc u.loc),.barrier] (Unique.ptr q :: vs) (localFrame u (during m u))) := by
  have rest := returnVoid (dst := dst) (k := k) (vs := vs) h
  cases q with
  | none => exact Region.one (b.action.deleteNull _ _ _ _ _ _ rfl) rfl rest
  | some j =>
    have present : Unique.Target (localFrame u (during m u)) (some j) :=
      h.retained.transport (fun _ _ lt => Method.prior lt)
    obtain ⟨asset,alloc,plain⟩ := present
    have released : Dynamic.released (localFrame u (during m u)) j =
        localFrame u (dispose (during m u) (some j)) := by
      have lt := Unique.Target.bound h.retained
      simp [dispose,Dynamic.released,localFrame,Method.body,Method.frame,Method.Arg.attach,
        Memory.enter,Array.setIfInBounds,Array.set_push,lt,Nat.lt_succ_of_lt lt]
    refine Region.one (b.action.deallocate _ _ _ _ _ alloc plain rfl) ?_ rest
    rw [← released]
    exact Action.deleteStep _ _ _ _ alloc plain

theorem receiver (h : Ready m u q) :
    Method.Direct m u.loc ((cell u).header .live) b.owner :=
  ⟨h.nz,h.header,Nat.zero_lt_succ 0,rfl,.inl rfl,rfl,rfl,rfl,h.field.runtime⟩

/-- The actual source dispatch has a single successor. Enter the lexical
    scope, read this and the pointer field in the destroying receiver,
    then check the entire cleanup path before the caller's continuation. -/
theorem enters (h : Ready m u q) (room : m.blocks.size + 1 ≤ 2^31) (k : Code) (vs : Stack) :
    ∀ t ∈ outgoing Pair.b (.live [.destroy dropB.call.key (.loc u.loc)] vs m),
      Region b Pair.b dst k t := by
  have first := Realization.destroyStep (body := dropB.fn.body) validB.binding rfl
    (receiver h) rfl rfl rfl dropB.nonemptyKey room vs []
  rw [first.1]
  intro t step
  obtain rfl := List.mem_singleton.mp step
  have field : Indexed.Slot (during m u) u.field (u.image q) 0 (.ptr .int) .live (Unique.ptr q) :=
    h.field.transport (by
      simp [during,OneField.ending,OneField.replace,cell,Unique.Site.field,Nat.ne_of_lt h.before])
      h.field.runtime
  apply Region.seq
  apply Region.block
  apply Region.discard
  apply Region.delete
  refine Region.Reads.cast (Region.Reads.field
    (f := ⟨ptrB.field.id,false,some u.field,0⟩) h.active rfl rfl)
    ((Method.slot field).load (Unique.ptr_readable q)) _ _ (tail h _ k vs)

#print axioms order
#print axioms tail
#print axioms enters

end DestroyRegion
