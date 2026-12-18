import Theseus.LifetimeFailure
import Theseus.LifetimeAdopt

namespace Theseus.Lifetime

variable {p : Program} {n child : String} {cost off left sub : Nat} {allow : Bool}
  {ns : List String} {r : Request p n cost} {tail : List Member} {k : Code}
  {c : Cursor r allow (child :: ns) (sub + left)}

def childK (child : String) (k : Code) := Instr.initField (info child) none (field child) :: k

def requestChild (c : Cursor r allow (child :: ns) (sub + left))
    (site : Site c.m child ⟨c.i,0⟩ (freshBlock r.a child off) (thisScope c.j) r.outer
      (childK child k)) (clear : Clear (childK child k)) : Request p child sub :=
  ⟨c.m, r.g, ⟨c.i,0⟩, freshBlock r.a child off, thisScope c.j, r.outer,
    childK child k, c.kids ++ r.q, c.world, c.members, site, Nat.lt_trans r.later c.early,
    clear, by have := c.budget; have := r.room; omega⟩

theorem advance_child (rest : c.rest = slot child c.i off :: tail)
    (slots : Slots c.m r.a (c.i+1) ns tail)
    (site : Site c.m child ⟨c.i,0⟩ (freshBlock r.a child off) (thisScope c.j) r.outer
      (childK child k)) (clear : Clear (childK child k))
    (next : ∀ d : Cursor r allow ns left,
      Safe p false (d.kids ++ r.q) (.live k [] d.m)) :
    (requestChild c site clear).success allow := by
  intro out fs bytes kids acts
  simp only [requestChild, Request.outer, claim, freshBlock, childK, reduceCtorEq, ↓reduceIte]
  intro w sc here same _ newer budget desc matched forest
  have early := c.early
  have later := c.limit
  simp only [List.length_cons] at later
  have fits := c.fits
  have parent := (same _ (by omega : r.a.block < c.m.blocks.size)
    (Nat.ne_of_lt early)).trans c.active.present
  have ptr := (same _ fits (by change c.j ≠ c.i; omega)).trans c.active.ptr
  have fields : c.b.fields = c.first ++ slot child c.i off :: tail := by
    rw [c.shape, rest]; rfl
  have chain := c.active.chain.frame (out := out)
    (fun i le => same _ (by omega) (by change i ≠ c.i; omega))
  refine transfer (k := k) w r.later early (by omega) sc ptr parent c.active.index c.active.size c.active.phase
    c.active.plain chain (find_slot fields c.unique) (c.plain child (.head _)) here
    rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro final w' scopes size keep
  let b := opened (freshBlock r.a child off) fs bytes
  let x := adoptedDebt c.i child b
  have prev (i : Nat) (lt : i < c.m.blocks.size) (ne : i ≠ c.i) :
      final.blocks[i]? = c.m.blocks[i]? := (keep i ne).trans (same _ lt ne)
  have active : Active final n r.a c.b c.j r.outer :=
    ⟨scopes, (keep _ (by omega)).trans ptr, (keep _ (by omega)).trans parent, c.active.earlier,
      c.active.index, c.active.size, c.active.phase, c.active.plain, c.active.zero,
      chain.frame (fun i le => keep i (by omega))⟩
  have new : Newer r.start (x :: (kids ++ c.kids)) := by
    intro i hit
    change i ∈ c.i :: ids (kids ++ c.kids) at hit
    rw [show ids (kids ++ c.kids) = ids kids ++ ids c.kids by simp [ids]] at hit
    rcases List.mem_cons.mp hit with eq | hit
    · exact eq.symm ▸ c.range
    · rcases List.mem_append.mp hit with h | h
      · have := newer _ h
        have := c.range
        omega
      · exact c.newer _ h
  have desc' : Describes p allow x :=
    ⟨desc.func, desc.ordinary, desc.named, desc.plain, desc.single, desc.due⟩
  have extended : Forest p allow (x :: (kids ++ c.kids)) ((dtor child,.loc ⟨c.i,0⟩) :: c.acts) :=
    .push desc' rfl matched forest c.forest
  have fresh := c.range
  let d : Cursor r allow ns left :=
    { m := final, b := c.b, bytes := c.bytes, j := c.j, i := c.i+1
      first := c.first ++ [slot child c.i off], rest := tail
      kids := x :: (kids ++ c.kids), acts := (dtor child,.loc ⟨c.i,0⟩) :: c.acts
      world := by rw [List.cons_append, List.append_assoc]; exact w'
      active := active
      shape := by rw [c.shape,rest,List.append_assoc]; rfl
      unique := c.unique
      plain := fun name mem => c.plain name (.tail _ mem)
      slots := slots.frame (fun i ge lt => prev i (by omega) (by omega))
      range := by omega
      limit := by omega
      frame := fun i lt ne => (prev i (by omega) (by omega)).trans (c.frame i lt ne)
      newer := new
      matchesPrefix := c.matchesPrefix.push (x := x) rfl rfl
      forest := extended
      budget := by
        have h := c.budget
        simp only [bill, List.length_append, List.length_cons] at budget h ⊢
        omega }
  have endStep := next d
  change Safe p false ((x :: (kids ++ c.kids)) ++ r.q) (.live k [] final) at endStep
  rw [List.cons_append,List.append_assoc] at endStep
  exact endStep


theorem Slots.retain {m out : Memory} {a i ns fs} (h : Slots m a i ns fs)
    (keep : ∀ j b, i ≤ j → m.blocks[j]? = some (some b) → out.blocks[j]? = some (some b)) :
    Slots out a i ns fs := by
  induction h with
  | nil => exact .nil
  | cons here _ ih =>
    exact .cons (keep _ _ (Nat.le_refl _) here) (ih fun j b ge => keep j b (by omega))

/-- The child has already run all its internal destructors. End it before
searching for the parent's cleanup. The parent still owns the completed
prefix. Neither the failed slot nor any later field issues an action. -/
theorem failed_child {fail : Bool} (rest : c.rest = slot child c.i off :: tail)
    (slots : Slots c.m r.a (c.i+1) ns tail)
    (site : Site c.m child ⟨c.i,0⟩ (freshBlock r.a child off) (thisScope c.j) r.outer
      (childK child (bodyCode ns fail ++ callTail n r.a r.k)))
    (clear : Clear (childK child (bodyCode ns fail ++ callTail n r.a r.k)))
    (failure : r.failure) :
    (requestChild c site clear).failure := by
  intro out ex fs bytes
  simp only [requestChild, Request.outer, claim, freshBlock, childK, reduceCtorEq, ↓reduceIte]
  intro w sc here frame limit raised
  have early := c.early
  have last := c.limit
  simp only [List.length_cons] at last
  have first := c.range
  have old := r.later
  have untouched (i) (ne : i ≠ c.i) (diff : i ≠ r.g.block) (b)
      (h : c.m.blocks[i]? = some (some b)) := frame i ne diff b h
  have notDue := w.pending.avoid here (.inl (by simp [opened]))
  refine member_retire w here rfl (.inl rfl) ⟨child,rfl⟩ (by omega) notDue ?_
  intro dead wd scopes size ended keep
  have stable (i) (ne : i ≠ c.i) (diff : i ≠ r.g.block) (b)
      (h : c.m.blocks[i]? = some (some b)) := (keep i ne).trans (untouched i ne diff b h)
  have raised' : Raised r.g dead ex := by
    apply raised.keep
    intro i _ h
    have ne : i ≠ c.i := by
      rintro rfl
      rw [here] at h
      cases (congrArg Block.storage (Option.some.inj (Option.some.inj h)))
    exact (keep i ne).trans h
  have saved : Slots dead r.a (c.i+1) ns tail := by
    have aux : ∀ i b, c.i+1 ≤ i → c.m.blocks[i]? = some (some b) →
        dead.blocks[i]? = some (some b) := fun i b le h => stable i (by omega) (by omega) b h
    exact slots.retain aux
  refine c.unwind (pre := .initField (info child) none (field child) :: bodyCode ns fail)
    failure wd ?_ ?_ (stable _ (by omega) (by omega) _ c.active.present)
    (stable _ (by omega) (by omega) _ c.active.ptr) (scopes.trans sc)
    (.inr ⟨_,_,rfl,ended,rfl⟩) ?_ raised' ?_
  · have := c.budget
    unfold bill at *
    omega
  · intro i ne diff b h
    have := (Array.getElem?_eq_some_iff.mp h).choose
    exact stable _ (by omega) diff b (c.frame.outside i ne diff b h)
  · intro final unchanged
    have empty := (saved.frame (out := final) fun i _ lt => unchanged i (by omega)).empty
    have current := (unchanged _ (by omega : c.i ≠ c.j)).trans ended
    rw [rest, ← List.singleton_append, Memory.fieldActions_append, empty]
    simp +decide [Memory.fieldActions, slot, current, guard]
  · exact skip_body ns fail ex n r.a r.k

end Theseus.Lifetime
