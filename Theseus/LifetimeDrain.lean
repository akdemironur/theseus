import Theseus.LifetimeForest
import Theseus.LifetimeDestructor

namespace Theseus.Lifetime
variable {p : Program} {g : Addr} {m : Memory} {q r : Queue}
    {xs : Actions} {k : Code} {allow : Bool}

theorem Forest.drain (forest : Forest p allow q xs)
    (world : World p g m (q ++ r)) (armed : Armed allow k)
    (room : m.blocks.size + 3 * q.length ≤ 2^31)
    (next : ∀ out, World p g out r → Shift g m out q → Safe p true r (.live k [] out)) :
    Safe p true (q ++ r) (.live (commands xs ++ k) [] m) := by
  induction forest generalizing m r k with
  | nil => exact next _ world (.refl _ _)
  | @push children inside older after x desc kind act _ _ sub rest =>
    simp only [List.cons_append, List.append_assoc] at world ⊢
    simp only [List.length_cons, List.length_append] at room
    have sep := (List.nodup_cons.mp world.pending.distinct).1
    have ne : x.addr.block ≠ g.block := fun eq => world.apart (eq ▸ mem_id (.head _))
    have dis : x.addr.block ∉ ids children := by
      intro hit
      apply sep
      simp only [List.map_append]
      exact List.mem_append_left _ hit
    refine destructor (k := commands after ++ k) world desc (armed.actions after)
      (by omega) ?_
    intro mid w1 change here
    obtain ⟨ty,_,_,tag,_⟩ := desc.func
    refine member_schedule here (.inr rfl) ⟨ty,tag⟩ desc.plain (act mid w1.pending.left) w1 ?_
    refine sub w1 ((armed.actions after).more fun _ => trivial) (by have := change.bound; simp at this; omega) ?_
    intro done w2 insideChange
    have same := insideChange.keep _ ne dis _ here
    have remain : x.addr.block ∉ ids (older ++ r) := by
      intro hit
      apply sep
      rw [List.map_append]
      exact List.mem_append_right _ hit
    have prev := change.join insideChange
    have adv : done.blocks.size ≤ m.blocks.size + 2 * (children.length + 1) := by
      simpa using prev.bound
    generalize addr : x.addr = a at *
    obtain ⟨i,j⟩ := a
    have ix := (world.pending.valid x (.head _)).2.1
    rw [addr] at ix
    change j = 0 at ix
    subst j
    refine member_retire w2 same kind (.inr rfl) ⟨ty,tag⟩ ne remain ?_
    intro dead w3 scopes size _ keep
    refine rest w3 armed (by omega) ?_
    intro out w4 tail
    refine next out w4 ⟨?_, tail.scopes.trans (scopes.trans prev.scopes), ?_, ?_⟩
    · intro j diff no b slot
      simp only [ids, List.map_cons, List.map_append, List.mem_cons, List.mem_append,
        not_or, addr] at no
      apply tail.keep j diff no.2.2
      rw [keep _ no.1]
      apply prev.keep j diff _ b slot
      change j ∉ ids (x :: children)
      simp only [ids, List.map_cons, List.mem_cons, not_or, addr]
      exact ⟨no.1,no.2.1⟩
    · exact Nat.le_trans prev.grows (size ▸ tail.grows)
    · have := tail.bound
      simp only [List.length_cons, List.length_append]; omega

end Theseus.Lifetime
