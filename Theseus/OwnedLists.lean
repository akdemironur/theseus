import Theseus.CoreSafety

/-! Lifting the per-instruction frame to arbitrary lists and subpaths.
The set of automatic *storage* roots includes declarations while the
initializer is still running. The lexical *action* list contains only
successfully registered roots, including retained gaps. -/

namespace Theseus.Owned
open Lifetime

variable {m n : Memory} {xs : List Nat} {i r : Nat}

/-- All extant complete record slots, in allocation order. -/
def owners (m : Memory) : List Nat :=
  (List.range m.blocks.size).filter fun i =>
    m.blocks[i]?.join.any fun b => record b && decide (b.storage = .auto)

theorem mem_owners : i ∈ owners m ↔ Root m i := by
  simp only [owners,List.mem_filter,List.mem_range,Option.any_eq_true,Option.join_eq_some_iff,
    Bool.and_eq_true,record_iff,decide_eq_true_eq]
  exact ⟨And.right,fun root => ⟨(Array.getElem?_eq_some_iff.mp root.choose_spec.1).choose,root⟩⟩

structure Inventory (m : Memory) (xs : List Nat) : Prop where
  unique : xs.Nodup
  roots : ∀ i ∈ xs, Root m i

theorem inventory (m : Memory) : Inventory m (owners m) :=
  ⟨List.filter_sublist.nodup List.nodup_range,fun _ => mem_owners.mp⟩

theorem Inventory.disjoint (h : Inventory m xs) (valid : Forest m) {i j k : Nat}
    (hi : i ∈ xs) (hj : j ∈ xs) (ne : i ≠ j)
    (left : Contained m i k) (right : Contained m j k) : False :=
  ne (valid.separated ⟨h.roots i hi,left⟩ ⟨h.roots j hj,right⟩)

def Keeps (m n : Memory) (xs : List Nat) : Prop := ∀ i ∈ xs, Preserved m n i

theorem Inventory.after (h : Inventory m xs) (keep : Keeps m n xs) : Inventory n xs :=
  ⟨h.unique,fun i mem => ((keep i mem).owner ⟨h.roots i mem,.self⟩).1⟩

/-- A fresh allocation is necessarily the focus of the step, hence
*every* previously owned slot and registration is preserved. -/
theorem Frame.push (h : Frame m n) (fm : Forest m) (fn : Forest n)
    (inv : Inventory m xs) (fresh : ¬Root m r) (gain : Root n r) :
    Inventory n (r :: xs) ∧ Keeps m n xs := by
  obtain ⟨q,old,new⟩ := h
  have eq : r = q := by
    apply Classical.byContradiction
    exact fun ne => fresh ((new.other fn gain ne).owner ⟨gain,.self⟩).1
  subst q
  have separate : r ∉ xs := fun mem => fresh (inv.roots r mem)
  have keep : Keeps m n xs := fun i mem =>
    old.other fm (inv.roots _ mem) (by rintro rfl; contradiction)
  refine ⟨⟨List.nodup_cons.mpr ⟨separate,inv.unique⟩,?_⟩,keep⟩
  exact List.forall_mem_cons.mpr ⟨gain,(inv.after keep).roots⟩

theorem Frame.pop (h : Frame m n) (fm : Forest m)
    (inv : Inventory m (r :: xs)) (gone : ¬Root n r) :
    Inventory n xs ∧ Keeps m n xs := by
  obtain ⟨q,old⟩ := h.one_tree fm
  obtain ⟨root,tail⟩ := List.forall_mem_cons.mp inv.roots
  obtain ⟨sep,nd⟩ := List.nodup_cons.mp inv.unique
  have eq : r = q := by
    apply Classical.byContradiction
    exact fun ne => gone ((old r root ne).owner ⟨root,.self⟩).1
  subst q
  have keep : Keeps m n xs := fun i mem =>
    old _ (tail _ mem) (by rintro rfl; contradiction)
  exact ⟨(Inventory.mk nd tail).after keep,keep⟩

/-- Forget one owner precisely when an edit changes a previously held
tree. The fold maintains the order of the input list, even for repeated
changes to the same root or interspersed fresh allocations. -/
def survivors (xs changed : List Nat) : List Nat :=
  changed.foldl (fun acc r => acc.filter (· != r)) xs

theorem mem_survivors {changed : List Nat} :
    i ∈ survivors xs changed ↔ i ∈ xs ∧ i ∉ changed := by
  induction changed generalizing xs with
  | nil => simp [survivors]
  | cons r rs ih =>
    change i ∈ survivors (xs.filter (· != r)) rs ↔ _
    simp [ih,and_assoc]

theorem survivors_sublist (xs changed : List Nat) : (survivors xs changed).Sublist xs := by
  induction changed generalizing xs with
  | nil => exact .refl _
  | cons r rs ih => exact (ih _).trans List.filter_sublist

end Theseus.Owned

namespace Theseus.Ledger

/-- A new lexical slot is issued by initial registration alone. -/
def Event.declaration : Event → Option (Addr × String)
  | .registered t false => some (t.addr,t.dtor)
  | _ => none

theorem replay_reverse {w : List Event} {b : Book} (past : replay empty w = some b) :
    (b.roots.map Root.slot).Sublist (w.filterMap Event.declaration).reverse := by
  refine replay_induction (fun w b =>
    (b.roots.map Root.slot).Sublist (w.filterMap Event.declaration).reverse) .slnil ?_ past
  intro w b e c ih step
  rw [(post_sound step).1.slots, List.filterMap_append, List.reverse_append]
  cases e with
  | automatic t =>
    simp only [lexical]
    split
    · exact (List.tail_sublist _).trans ih
    · exact ih
  | registered t isMember =>
    cases isMember
    · exact .cons_cons _ ih
    · exact ih
  | _ => exact ih

end Theseus.Ledger

namespace Theseus.CoreLife
open Ledger

/-- An edit log produced by actual steps. Fresh allocations, scope pushes,
and shared writes do not by themselves count as changes to older owners.
An index is included only with evidence of a genuine change. -/
inductive Edits (p : Program) : State → List Event → List Nat → State → Prop where
  | refl : Edits p s [] [] s
  | keep : Step p .all (.live k vs m) (.live l us n) →
      (∀ i, Owned.Root m i → Owned.Preserved m n i) →
      Edits p (.live l us n) v edits t →
      Edits p (.live k vs m) (observe (.live k vs m) (.live l us n) ++ v) edits t
  | change : Step p .all (.live k vs m) (.live l us n) →
      Owned.Root m r → ¬Owned.Preserved m n r →
      (∀ i, Owned.Root m i → i ≠ r → Owned.Preserved m n i) →
      Edits p (.live l us n) v edits t →
      Edits p (.live k vs m) (observe (.live k vs m) (.live l us n) ++ v) (r :: edits) t

variable {m n : Memory} {k l : Code} {vs us : Stack} {p : Program} {s t : State}
  {w v : List Event} {xs edits : List Nat}

/-- The selected slots occur in their original reverse registration
order *and* in the current physical scope stack in that order. -/
theorem Accepted.lexical_order (h : Accepted p)
    (run : Walk p .all (initial p) w (.live k vs m)) :
    ∃ b, Invariant w (.live k vs m) b ∧ ∀ slots : List (Addr × String), slots.Sublist (b.roots.map Ledger.Root.slot) →
      slots.Sublist (w.filterMap Event.declaration).reverse ∧ slots.Sublist (exits m) := by
  obtain ⟨b,before,_⟩ := h.safety run
  refine ⟨b,before,fun slots sel => ⟨sel.trans (replay_reverse before.history),?_⟩⟩
  exact (sel.trans (List.sublist_append_right _ _)).trans before.current.2.1.registered

theorem Edits.erase (h : Edits p s w edits t) : Walk p .all s w t := by
  induction h with
  | refl => exact .refl
  | keep st _ _ ih | change st _ _ _ _ ih => exact .cons st ih

theorem Accepted.edits_of_walk (h : Accepted p) (prior : Walk p .all (initial p) w s)
    (part : Walk p .all s v t) (live : ∃ l us n, t = .live l us n) :
    ∃ changed, Edits p s v changed t := by
  induction part generalizing w with
  | refl => exact ⟨_,.refl⟩
  | @cons s mid v t st rest ih =>
    obtain ⟨changes,tail⟩ := ih (prior.trans (.single st)) live
    cases s with
    | final => cases st
    | live k vs m =>
      cases mid with
      | final =>
        cases rest with
        | refl => obtain ⟨_,_,_,bad⟩ := live; contradiction
        | cons impossible _ => cases impossible
      | live l us n =>
        obtain ⟨r,others⟩ := h.frame prior st
        by_cases touched : Owned.Root m r ∧ ¬Owned.Preserved m n r
        · exact ⟨_,.change st touched.1 touched.2 others tail⟩
        · refine ⟨_,.keep st ?_ tail⟩
          intro i root
          by_cases eq : i = r
          · subst r
            exact Classical.byContradiction (fun bad => touched ⟨root,bad⟩)
          · exact others _ root eq

private theorem Edits.untouched (h : Edits p s v edits t) :
    ∀ {k vs m l us n i}, s = .live k vs m → t = .live l us n →
      Owned.Root m i → i ∉ edits → Owned.Preserved m n i := by
  induction h with
  | refl =>
    rintro _ _ _ _ _ _ i rfl eq _ _
    cases eq
    exact ⟨fun _ _ _ here => ⟨here,rfl⟩⟩
  | keep _ all _ ih =>
    intro _ _ _ _ _ _ i eq last root free
    cases eq
    have keep := all _ root
    exact keep.trans (ih rfl last (keep.owner ⟨root,.self⟩).1 free)
  | change _ _ _ all _ ih =>
    intro _ _ _ _ _ _ i eq last root free
    cases eq
    obtain ⟨ne,away⟩ := not_or.mp (mt List.mem_cons.mpr free)
    have keep := all _ root ne
    exact keep.trans (ih rfl last (keep.owner ⟨root,.self⟩).1 away)

/-- Fold the changes of an arbitrary finite subpath over *any* list of
distinct owners at entry. Retain the precise registration and every field
of each surviving tree. A concrete inventory always exists by
`Owned.inventory`, irrespective of how many trees are still being built. -/
theorem Accepted.fold_frames (h : Accepted p)
    (prior : Walk p .all (initial p) w (.live k vs m))
    (part : Walk p .all (.live k vs m) v (.live l us n)) :
    ∃ changed, Edits p (.live k vs m) v changed (.live l us n) ∧
       ∀ xs, Owned.Inventory m xs →
         Owned.Inventory n (Owned.survivors xs changed) ∧
         Owned.Keeps m n (Owned.survivors xs changed) := by
  obtain ⟨changed,log⟩ := h.edits_of_walk prior part ⟨_,_,_,rfl⟩
  refine ⟨changed,log,fun xs inv => ?_⟩
  have sub := Owned.survivors_sublist xs changed
  have entry : Owned.Inventory m (Owned.survivors xs changed) :=
    ⟨sub.nodup inv.unique,fun i mem => inv.roots i (sub.subset mem)⟩
  have keep : Owned.Keeps m n (Owned.survivors xs changed) :=
    fun _ mem => log.untouched rfl rfl (entry.roots _ mem) (Owned.mem_survivors.mp mem).2
  exact ⟨entry.after keep,keep⟩


/-- A new root is fresh with respect to the whole earlier inventory,
including any other roots in the same scope. A disappearing root leaves
every disjoint tree intact. -/
theorem Accepted.inventory_step (h : Accepted p)
    (prior : Walk p .all (initial p) w (.live k vs m))
    (st : Step p .all (.live k vs m) (.live l us n)) :
    (∀ r xs, Owned.Inventory m xs → r ∉ Owned.owners m → r ∈ Owned.owners n →
      Owned.Inventory n (r :: xs) ∧ Owned.Keeps m n xs) ∧
    (∀ r xs, Owned.Inventory m (r :: xs) → r ∉ Owned.owners n →
      Owned.Inventory n xs ∧ Owned.Keeps m n xs) := by
  obtain ⟨_,before,next⟩ := h.safety prior
  obtain ⟨_,edge,after⟩ := next _ st
  have fr : Owned.Frame m n := edge.frame
  exact ⟨fun _ _ inv fresh gain => fr.push before.current.1 after.current.1 inv
      (mt Owned.mem_owners.mpr fresh) (Owned.mem_owners.mp gain),
    fun _ _ inv gone => fr.pop before.current.1 inv (mt Owned.mem_owners.mpr gone)⟩

end Theseus.CoreLife
