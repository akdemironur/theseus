import Theseus.Library.Mini.TrackedAssign
import Theseus.Library.Mini.TrackedRule

/-! A pair of tracked ownership assertions may be issued for a fresh
element and its moved-from source or for two updated old elements. -/
noncomputable section
namespace Theseus.Library.Mini.Tracked.Transfer
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {m out : Memory} {q r : Plan} {x y : Item}

theorem issue {xs : Batch} {W : Nat → Prop} (cover : Covers m xs W)
    (dst : ItemAt out q x) (src : ItemAt out r y) (apart : ∀ j, x.owns j → ¬y.owns j)
    (origin : ∀ j, writes x y j → W j ∨ m.blocks.size ≤ j)
    (keep : ∀ j, j < m.blocks.size → ¬W j → out.blocks[j]? = m.blocks[j]?) :
    heap γ m ∗ tickets γ xs ⊢ |==> (heap γ out ∗ pair concrete γ q r x y) := by
  have unique : ((itemBatch q x ++ itemBatch r y).map Prod.fst).Nodup := by
    rw [List.map_append,List.nodup_append]
    refine ⟨itemBatch.unique _ _,itemBatch.unique _ _,?_⟩
    rintro a ha b hb rfl
    exact apart _ (itemBatch.member ha) (itemBatch.member hb)
  have step := heap.exchange (γ := γ) cover unique
    (fun _ _ mem => (List.mem_append.mp mem).elim (itemBatch.valid dst) (itemBatch.valid src))
    (by
      intro k mem
      rw [List.map_append,List.mem_append] at mem
      exact origin k.1 (mem.imp itemBatch.member itemBatch.member))
    keep dst.plan.runtime
  unfold pair
  rw [show concrete.own = item from rfl]
  unfold item
  iintro ⟨W,T⟩
  imod step $$ [$W $T] with ⟨W,T⟩
  imodintro
  iframe W
  iapply (tickets.append _ _).1 $$ T

theorem inspect (dst : ItemLayout m x) (src : ItemLayout m y) :
    heap γ m ∗ pair concrete γ q r x y ⊢ ⌜ItemAt m q x ∧ ItemAt m r y⌝ := by
  change heap γ m ∗ item γ q x ∗ item γ r y ⊢ _
  iintro ⟨W,D,S⟩
  ihave %left := item.read dst $$ [$W $D]
  ihave %right := item.read src $$ [$W $S]
  ipureintro
  exact ⟨left,right⟩

theorem assignment {p : Program} (link : Header.Linked library p) : Assignment p concrete := by
  constructor
  · intro γ m q r x y k vs left right apart ordinary room i order stack hd
    refine Rule.inspect (inspect (m := m) (q := q) (r := r) (x := x) (y := y) left right) ?_
    rintro ⟨d,s⟩
    obtain ⟨out,run,change,a,b⟩ := assign (i := i) link d s apart hd ordinary room
    refine Rule.lift (out := out) (exit := .value (.loc x.loc)) (word := []) run ?_
    have cover := (itemBatch.covers d).append (itemBatch.covers s)
    have step := issue (γ := γ) cover a b apart (fun _ hit => .inl hit) change.same
    unfold assigned
    change heap γ m ∗ item γ q x ∗ item γ r y ⊢ _
    unfold item
    iintro ⟨W,D,S⟩
    ihave T := (tickets.append _ _).2 $$ [$D $S]
    imod step $$ [$W $T] with ⟨W,P⟩
    imodintro
    iframe
    ipureintro
    exact ⟨rfl,rfl,change,a.layout,b.layout⟩
  · intro γ m q x k vs live ordinary room i order stack hd
    rw [show concrete.own = item from rfl]
    refine Rule.inspect (item.read (m := m) (r := q) (x := x) (phase := .live) live) ?_
    intro h
    have post : ItemAt (Method.padded m 1) q x :=
      h.transport (fun _ _ lt => Object.holes_at lt 1) h.plan.runtime
    refine Rule.lift (out := Method.padded m 1) (exit := .value (.loc x.loc)) (word := [])
      (self (i := i) link h hd ordinary room) ?_
    have step := heap.exchange (γ := γ) (itemBatch.covers h) (itemBatch.unique q x)
      (fun _ _ => itemBatch.valid post) (fun _ mem => .inl (itemBatch.member mem))
      (fun _ lt _ => Object.holes_at lt 1) post.plan.runtime
    unfold unchanged
    rw [show concrete.own = item from rfl]
    unfold item
    iintro ⟨W,T⟩
    imod step $$ [$W $T] with ⟨W,T⟩
    imodintro
    iframe
    ipureintro
    exact ⟨rfl,rfl,rfl,post.layout⟩

end Theseus.Library.Mini.Tracked.Transfer
