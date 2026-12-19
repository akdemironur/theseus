import Theseus.Library.Unique.Record

/-! Update the complete record footprint while keeping the incoming
asset separate. A move rewrites both fields and consumes just the old
destination's optional allocation. -/
noncomputable section
namespace Theseus.Library.Unique
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {m out : Memory} {s d : Site} {γ : GName} {q r u v : Point} {h : Holding}
  {n : Nat} {writes : Nat → Prop} {j : Nat}

theorem Layout.separate (a : Layout m s) (b : Layout m d) (ne : s.root ≠ d.root)
    (hs : s.ownsBlock j) (hd : d.ownsBlock j) : False := by
  obtain ⟨x,hx⟩ := a.member
  obtain ⟨y,hy⟩ := b.member
  rcases hs with rfl|rfl <;> rcases hd with eq|eq
  · exact ne eq
  · rw [← eq,a.header] at hy
    have same := congrArg Block.storage (Option.some.inj (Option.some.inj hy))
    cases same
  · rw [eq,b.header] at hx
    have same := congrArg Block.storage (Option.some.inj (Option.some.inj hx))
    cases same
  · rw [eq,hy] at hx
    have same := congrArg Block.position (Option.some.inj (Option.some.inj hx))
    exact ne (congrArg Prod.fst (Option.some.inj same.symm))

theorem Post.runtime (post : Post m out n writes q) (rt : m.constantFloor = none) :
    out.constantFloor = none := by simpa [Memory.constantFloor,post.scopes] using rt

theorem handle.transfer (l : Layout m s) (target : Target m (targetOf h))
    (ready : Ready out s r) (post : Post m out n writes (targetOf h))
    (inside : ∀ j, writes j → s.ownsBlock j) :
    heap γ m ∗ handle γ s q ∗ asset γ h ⊢ |==> (heap γ out ∗ handle γ s r) := by
  have exchange := heap.exchange (γ := γ)
    ((record.covers (q := q) l).append (payload.covers target))
    (record.unique (q := r) ready.layout) (fun _ _ => record.valid ready)
    (fun _ mem => .inl (.inl (record.inside mem)))
    (fun j lt no => post.other j lt (fun w => no (.inl (inside _ w))) (fun eq => no (.inr eq)))
    ready.runtime
  unfold handle
  iintro ⟨H,X,A⟩
  ihave T := payload.asset.2 $$ A
  ihave all := (tickets.append (record s q) (payload h)).2 $$ [$X $T]
  iapply exchange $$ [$H $all]

theorem handle.move (old : Layout m s) (src : Layout m d) (target : Target m (targetOf h))
    (dest : Ready out s u) (after : Ready out d v)
    (post : Post m out n writes (targetOf h)) (ne : s.root ≠ d.root)
    (inside : ∀ j, writes j → s.ownsBlock j ∨ d.ownsBlock j) :
    heap γ m ∗ handle γ s q ∗ handle γ d r ∗ asset γ h ⊢
      |==> (heap γ out ∗ handle γ s u ∗ handle γ d v) := by
  let give := record s u ++ record d v
  have unique : (give.map Prod.fst).Nodup := by
    rw [show give = _ from rfl,List.map_append,List.nodup_append]
    refine ⟨record.unique dest.layout,record.unique after.layout,?_⟩
    rintro k left k' right rfl
    exact old.separate src ne (record.inside left) (record.inside right)
  have valid : ∀ k e, (k,e) ∈ give → Valid out k e := by
    intro k e mem
    exact (List.mem_append.mp mem).elim (record.valid dest) (record.valid after)
  have source : ∀ k ∈ give.map Prod.fst, s.ownsBlock k.1 ∨ d.ownsBlock k.1 := by
    intro k mem
    simp only [give,List.map_append,List.mem_append] at mem
    exact mem.imp record.inside record.inside
  have exchange := heap.exchange (γ := γ)
    (((record.covers (q := q) old).append (record.covers (q := r) src)).append
      (payload.covers target)) unique valid
    (fun k mem => .inl (.inl (source k mem)))
    (fun j lt no => post.other j lt (fun w => no (.inl (inside _ w))) (fun eq => no (.inr eq)))
    dest.runtime
  unfold handle
  iintro ⟨H,X,Y,A⟩
  ihave T := payload.asset.2 $$ A
  ihave both := (tickets.append (record s q) (record d r)).2 $$ [$X $Y]
  ihave all := (tickets.append (record s q ++ record d r) (payload h)).2 $$ [$both $T]
  imod exchange $$ [$H $all] with ⟨H,Z⟩
  imodintro
  iframe H
  iapply (tickets.append (record s u) (record d v)).1 $$ Z

end Theseus.Library.Unique
