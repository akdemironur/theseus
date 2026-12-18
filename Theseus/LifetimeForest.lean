import Theseus.LifetimeSyntax

/-! An entry owns the most recently completed forest of children, followed
by the older forest. A field list is interpreted by the core in whatever
store is current when control reaches member destruction. -/
namespace Theseus.Lifetime

abbrev Actions := List (String × Value)
def commands (xs : Actions) := xs.map fun (d,v) => Instr.destroy d v

def Matches (q : Queue) (fs : List Member) (xs : Actions) : Prop :=
  ∀ m, Pending m q → m.fieldActions fs = xs

inductive Forest (p : Program) (allow : Bool) : Queue → Actions → Prop where
  | nil : Forest p allow [] []
  | push {x : Debt} :
      Describes p allow x → x.block.storage = .member →
      Matches children x.block.fields inside → Forest p allow children inside →
      Forest p allow older after →
      Forest p allow (x :: (children ++ older)) ((x.dtor, .loc x.addr) :: after)

variable {p : Program} {g : Addr} {m out last : Memory} {a : Addr} {b : Block}
  {q r z : Queue} {x : Debt} {xs ys : Actions} {k : Code} {allow : Bool}

theorem Pending.left (h : Pending m (q ++ r)) : Pending m q :=
  ⟨(List.nodup_append.mp (by simpa [ids] using h.distinct : (ids q ++ ids r).Nodup)).1,
    fun t ht => h.valid t (List.mem_append_left _ ht),
    fun t ht => h.get t (List.mem_append_left _ ht)⟩

theorem Pending.right (h : Pending m (q ++ r)) : Pending m r :=
  ⟨(List.nodup_append.mp (by simpa [ids] using h.distinct : (ids q ++ ids r).Nodup)).2.1,
    fun t ht => h.valid t (List.mem_append_right _ ht),
    fun t ht => h.get t (List.mem_append_right _ ht)⟩

theorem Pending.avoid {i : Nat} (h : Pending m q)
    (atSlot : m.blocks[i]? = some (some b))
    (inactive : b.phase ≠ .live ∨ b.storage = .exception ∨
      (b.storage = .member ∧ b.destructor = none)) : i ∉ ids q := by
  intro hit
  obtain ⟨t, mem, rfl⟩ := List.mem_map.mp hit
  rw [h.get t mem] at atSlot
  cases atSlot
  obtain ⟨_, _, _, phase, _, _, shape⟩ := h.valid t mem
  rcases inactive with bad | bad | ⟨kind,bad⟩
  · exact bad phase
  · rcases shape with ⟨eq,_⟩ | ⟨eq,_⟩ <;> rw [eq] at bad <;> contradiction
  · rcases shape with ⟨_,eq,_⟩ | ⟨eq,_⟩
    · rw [eq] at bad; contradiction
    · rw [eq] at kind; contradiction

theorem Matches.push {fs : List Member} {n : String} {i off : Nat}
    (before : Matches r fs xs) (addr : x.addr = ⟨i,0⟩) (kind : x.block.storage = .member) :
    Matches (x :: (q ++ r)) (fs ++ [slot n i off]) ((x.dtor,.loc x.addr) :: xs) := by
  intro store ok
  have here := ok.get x (.head _)
  obtain ⟨_,_,_,_,_,_,shape⟩ := ok.valid x (.head _)
  have due : x.block.destructor = some x.dtor := by
    rcases shape with h | h
    · exact h.2.1
    · rw [h.1] at kind; contradiction
  have act : PendingMember store (slot n i off) x.dtor x.addr :=
    .registered rfl (by rw [addr]; rfl) here due
  rw [Memory.fieldActions_append, before store ok.tail.right, act.action]
  rfl

theorem Shift.join (h : Shift g m out q) (j : Shift g out last r) :
    Shift g m last (q ++ r) := by
  refine ⟨?_, j.scopes.trans h.scopes, Nat.le_trans h.grows j.grows, ?_⟩
  · intro i ne no c here
    simp only [ids, List.map_append, List.mem_append, not_or] at no
    exact j.keep i ne no.2 c (h.keep i ne no.1 c here)
  · have := h.bound
    have := j.bound
    rw [List.length_append]; omega

theorem Shift.refl (g : Addr) (m : Memory) : Shift g m m [] :=
  ⟨fun _ _ _ _ h => h, rfl, Nat.le_refl _, by simp⟩

theorem Armed.more (h : Armed allow k) {cmd : Instr} (clear : ∀ ex, SearchPast ex cmd) :
    Armed allow (cmd :: k) := fun eq ex => .past (clear ex) (h eq ex)

theorem Armed.actions (h : Armed allow k) (xs : Actions) :
    Armed allow (commands xs ++ k) := by
  induction xs with
  | nil => exact h
  | cons x _ ih => exact ih.more fun _ => trivial

theorem member_schedule (here : m.blocks[a.block]? = some (some b))
    (phase : b.phase = .constructing ∨ b.phase = .destroying) (recB : IsRecord b)
    (plain : b.elements = none) (actions : m.fieldActions b.fields = xs)
    (w : World p g m q)
    (next : Safe p true q (.live (commands xs ++ .endObject (.loc a) :: k) [] m)) :
    Safe p true q (.live (.destroyMembers (.loc a) :: k) [] m) := by
  refine .silent w.protect .destroyMembers rfl ⟨_,_,rfl,here,phase,recB⟩ ?_
  simp only [Memory.memberActions, here, plain, actions]
  exact next

theorem member_retire {i : Nat} (world : World p g m q)
    (here : m.blocks[i]? = some (some b)) (kind : b.storage = .member)
    (phase : b.phase = .constructing ∨ b.phase = .destroying) (recB : IsRecord b)
    (ne : i ≠ g.block) (no : i ∉ ids q)
    (next : ∀ dead, World p g dead q → dead.scopes = m.scopes →
      dead.blocks.size = m.blocks.size →
      dead.blocks[i]? = some (some {b with phase := .ended, scalarPrefix := none, destructor := none}) →
      (∀ j, j ≠ i → dead.blocks[j]? = m.blocks[j]?) → Safe p true q (.live k [] dead)) :
    Safe p true q (.live (.endObject (.loc ⟨i,0⟩) :: k) [] m) := by
  let dead := {m with blocks := m.blocks.setIfInBounds i (some {b with phase := .ended, scalarPrefix := none, destructor := none})}
  have keep (j) (diff : j ≠ i) : dead.blocks[j]? = m.blocks[j]? := by
    simp [dead, Ne.symm diff]
  refine .silent world.protect (.endObject (.nested here kind)) rfl ⟨_,_,rfl,here,phase,recB⟩
    (next dead ⟨?_, world.lookup, world.runtime, world.helperFn, ?_, world.apart, world.heap.set here rfl (by constructor <;> rfl)⟩
      rfl (by simp [dead]) (by simp [dead, (Array.getElem?_eq_some_iff.mp here).choose]) keep)
  · obtain ⟨nz,ix,c,h,rest⟩ := world.shared
    exact ⟨nz,ix,c,(keep _ ne.symm).trans h,rest⟩
  · exact world.pending.preserve fun t ht =>
      (keep _ (fun eq => no (eq ▸ mem_id ht))).trans (world.pending.get t ht)

end Theseus.Lifetime
