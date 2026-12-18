import Theseus.OwnedRoster

/-! Reading through a still-designated address after publication.
These results use the concrete memory operations, including the field
lookup by declaration id. They do not assume prior cell contents survived
the replacement. -/

namespace Theseus.Owned
open Lifetime Memory

variable {m : Memory} {r : Ledger.Root} {j : Nat} {x : Block} {f : Member} {sub : Addr}

private theorem found (unique : (x.fields.map Member.id).Nodup) (mem : f ∈ x.fields) :
    x.fields.find? (·.id == f.id) = some f := by
  obtain ⟨pre,post,fields⟩ := List.append_of_mem mem
  rw [fields,List.map_append,List.map_cons] at unique
  refine List.find?_eq_some_iff_append.mpr ⟨by simp,pre,post,fields,?_⟩
  intro g earlier
  have ne := (List.nodup_append.mp unique).2.2 g.id (List.mem_map_of_mem earlier) f.id (.head _)
  simp [ne]

private theorem element_ok (node : Node m j x) (here : m.blocks[j]? = some (some x)) :
    m.element ⟨j,0⟩ = .ok x := by
  simp [element,storageAt,node.nz,here,node.size]

/-- The pointer still denotes the same coordinate. The value read is the
*current* initialized scalar, with the owner's present generation. -/
theorem Roster.read (ro : Roster m r) (fm : Forest m) (pres : r.Present m)
    (live : r.phase = .live) (path : Contained m r.ticket.addr.block j)
    (proper : j ≠ r.ticket.addr.block) :
    ∃ x, m.blocks[j]? = some (some x) ∧ x.phase = .live ∧
      x.generation = r.ticket.generation ∧
      m.deref (.ptr ⟨j,0⟩) = .ok (.loc ⟨j,0⟩) ∧
      ∀ z : Int, x.scalarPrefix = none → x.cells.getD 0 x.fill = .num z →
        m.load (.loc ⟨j,0⟩) = .ok (.num z) := by
  obtain ⟨x,here,kind,phase,gen,_⟩ := ro.complete fm pres live path proper
  have node := fm j x here (.inr kind)
  have el := element_ok node here
  refine ⟨x,here,phase,gen,?_,?_⟩
  · simp [deref,el,node.elements,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · intro z scalar val
    simp [load,el,accessFault,cellPhase,scalar,phase,val]

/-- A named field can be selected from the live root or any nested
record. Distinct declarations need no distinct class types. -/
theorem Roster.member (ro : Roster m r) (fm : Forest m) (pres : r.Present m)
    (live : r.phase = .live) (path : Contained m r.ticket.addr.block j)
    (hb : m.blocks[j]? = some (some x)) (mem : f ∈ x.fields)
    (bind : f.binding = some sub) :
    m.member (.loc ⟨j,0⟩) f.id = .ok (.loc sub) := by
  obtain ⟨_,owner,ty,_⟩ := ro.root
  obtain ⟨_,here,tr,_⟩ := fm.descendant path owner (.inl ty)
  rw [hb] at here
  cases here
  have node := fm j x hb tr
  have phase : x.phase = .live := by
    by_cases eq : j = r.ticket.addr.block
    · subst j
      obtain ⟨_,here,_,ph,_⟩ := pres.1
      rw [hb] at here
      cases here
      exact ph.trans live
    · obtain ⟨_,here,_,ph,_⟩ := ro.coverage live j path eq
      rw [hb] at here
      cases here
      exact ph
  have access : m.recordAt ⟨j,0⟩ = .ok (⟨j,0⟩,x) := by
    simp [recordAt,element_ok node hb,phase,node.elements,Bind.bind,Except.bind,
      Pure.pure,Except.pure,show (Phase.live == Phase.reserved) = false by rfl,
      show (Phase.live == Phase.ended) = false by rfl]
  simp [Memory.member,access,found node.ids mem,bind,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem Roster.root_member (ro : Roster m r) (fm : Forest m) (pres : r.Present m)
    (live : r.phase = .live) (hb : m.blocks[r.ticket.addr.block]? = some (some x))
    (mem : f ∈ x.fields) (bind : f.binding = some sub) :
    m.member (.loc r.ticket.addr) f.id = .ok (.loc sub) := by
  have access := ro.member fm pres live .self hb mem bind
  rw [← ro.index] at access
  exact access

/-- A path through ordinary storage can be traversed from the actual
root address by a sequence of successful field selections. -/
theorem Roster.navigate (ro : Roster m r) (fm : Forest m) (pres : r.Present m)
    (live : r.phase = .live) (path : Contained m r.ticket.addr.block j) :
    ∃ names : List String, names.foldlM m.member (.loc r.ticket.addr) = .ok (.loc ⟨j,0⟩) := by
  suffices h : ∀ i, Contained m r.ticket.addr.block i → Contained m i j →
      ∃ names : List String, names.foldlM m.member (.loc ⟨i,0⟩) = .ok (.loc ⟨j,0⟩) by
    obtain ⟨names,access⟩ := h _ .self path
    refine ⟨names,?_⟩
    have eq : (⟨r.ticket.addr.block,0⟩ : Addr) = r.ticket.addr := by rw [← ro.index]
    rw [eq] at access
    exact access
  clear path
  intro i prior rest
  induction rest with
  | self => exact ⟨[],rfl⟩
  | field hb edge _ ih =>
    obtain ⟨names,tail⟩ := ih (extend prior (.field hb edge .self))
    obtain ⟨f,mem,a,bind,ref,rfl⟩ := edge
    obtain ⟨_,owner,ty,_⟩ := ro.root
    obtain ⟨_,here,tr,_⟩ := fm.descendant prior owner (.inl ty)
    rw [hb] at here; cases here
    obtain ⟨_,_,eq,ix,_⟩ := (fm _ _ hb tr).children f mem ref
    rw [bind] at eq; cases eq
    have same : (⟨a.block,0⟩ : Addr) = a := by rw [← ix]
    refine ⟨f.id :: names,?_⟩
    rw [List.foldlM_cons,ro.member fm pres live prior hb mem bind]
    rw [same] at tail
    exact tail

/-- A retained registration alone does not authorize selection during
a gap, even while the storage address still exists. -/
theorem Roster.gap_member (ro : Roster m r) (fm : Forest m) (pres : r.Present m)
    (gap : r.phase = .ended ∨ r.phase = .reserved) (id : String) :
    m.member (.loc r.ticket.addr) id = .error (.ub "object outside its lifetime") := by
  obtain ⟨_,owner,ty,_⟩ := ro.root
  obtain ⟨x,hb,_,ph,_⟩ := pres.1
  rw [hb] at owner; cases owner
  have el := element_ok (fm _ _ hb (.inl ty)) hb
  rw [← ro.index] at el
  rcases gap with h | h <;> simp [Memory.member,recordAt,el,ph,h,Bind.bind,Except.bind] <;> rfl

end Theseus.Owned
