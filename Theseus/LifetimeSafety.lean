import Theseus.LifetimeProgress
import Theseus.LifetimeChild
import Theseus.LifetimeInitial
import Theseus.LifetimeResults

/-! From a checked class table to *all* finite executions from initial.
The mutual induction follows by-value declarations. Its continuation
arguments concern arbitrary surrounding constructors, including those
with a partially completed list of children. -/
namespace Theseus.Lifetime

variable {p : Program} {allow : Bool} {n : String} {cost : Nat} {c : Class}

/-- A list of fields can be initialized in any valid cursor, with any
outer stack of obligations. The continuation here is the end of the list. -/
def Initializes (p : Program) (allow : Bool) (ns : List String) (left : Nat) :=
  ∀ {n cost} {r : Request p n cost} (fail : Bool) (cur : Cursor r allow ns left),
    r.failure →
    ((∀ child ∈ ns, Returns p child) → ∀ last : Cursor r allow [] 0, Safe p false (last.kids ++ r.q)
      (.live (bodyCode [] fail ++ callTail n r.a r.k) [] last.m)) →
    Safe p false (cur.kids ++ r.q)
      (.live (bodyCode ns fail ++ callTail n r.a r.k) [] cur.m)

theorem Initializes.cons {ns : List String} {left : Nat}
    (build : Builds p allow n cost (Returns p n)) (tail : Initializes p allow ns left) :
    Initializes p allow (n :: ns) (cost + left) := by
  intro name total r fail cur failed finish
  have slots : ∃ off fs, cur.rest = slot n cur.i off :: fs ∧
      cur.m.blocks[cur.i]? = some (some (freshBlock r.a n off)) ∧
      Slots cur.m r.a (cur.i+1) ns fs := by
    generalize eq : cur.rest = rest
    have h := cur.slots
    rw [eq] at h
    cases h with
    | cons here slots => exact ⟨_,_,rfl,here,slots⟩
  obtain ⟨_, _, rest, here, later⟩ := slots
  refine child_start cur rest here (r.clear.body _ _ ns fail) ?_
  intro site clear
  exact build (requestChild cur site clear)
    (fun ok => advance_child rest later site clear fun d =>
      tail fail d failed fun follow => finish (by
        intro x mem
        rcases List.mem_cons.mp mem with rfl | hit
        · exact ok
        · exact follow _ hit))
    (failed_child rest later site clear failed)

private theorem describe (cls : CheckedClass p allow c) {r : Request p c.name cost}
    (fs : List Member) (bytes : Nat) :
    Describes p allow ⟨r.a,dtor c.name,
      {opened r.b fs bytes with phase := .live, scalarPrefix := none}⟩ := by
  refine ⟨⟨_,_,_,r.site.ty,cls.esc,cls.destruct⟩,cls.barrier,?_,r.site.plain,r.site.single,r.site.owed⟩
  apply beq_eq_false_iff_ne.mpr
  intro eq
  have wrong := congrArg String.toList eq
  simp only [dtor, String.toList_append] at wrong
  exact (by decide : 'D' ≠ 'm') (List.cons.inj
    (show 'D' :: '.' :: c.name.toList = ['m','a','i','n'] from wrong)).1

private theorem finish_body (cls : CheckedClass p allow c) {r : Request p c.name cost}
    (success : c.fail = false → r.success allow) (failure : r.failure)
    (cur : Cursor r allow [] 0) :
    Safe p false (cur.kids ++ r.q)
      (.live (bodyCode [] c.fail ++ callTail c.name r.a r.k) [] cur.m) := by
  cases eq : c.fail with
  | true => exact cur.raise failure
  | false =>
    refine .silent cur.world.protect .skip rfl rfl ?_
    refine ctor_return cur.world r.later cur.active cur.sep ?_
    intro out world sc size keep
    have last : cur.rest = [] := by simpa using cur.slots.names
    have parent := (keep _ (Nat.ne_of_lt cur.active.earlier)).trans cur.active.present
    rw [cur.shape,last,List.append_nil] at parent
    have := cur.range
    have := cur.limit
    have := cur.fits
    refine success eq _ cur.first cur.bytes cur.kids cur.acts world sc parent ?_ (by omega)
      cur.newer ?_ (describe cls _ _) cur.matchesPrefix cur.forest
    · intro i lt ne
      exact (keep _ (by omega)).trans (cur.frame i lt ne)
    · have bound := cur.budget
      unfold bill at *
      omega

theorem CheckedClass.builds {children : Nat} (cls : CheckedClass p allow c)
    (inside : Initializes p allow c.members children) :
    Builds p allow c.name (c.members.length + 5 + children) (Returns p c.name) := by
  intro r success failure
  have space := r.room
  unfold bill at space
  refine launch cls r.world r.site r.later (by omega) ?_
  intro out fs bytes j world active slots index size keep
  let cur : Cursor r allow c.members children :=
    { m := out, b := opened r.b fs bytes, bytes, j, i := r.start.blocks.size
      first := [], rest := fs, kids := [], acts := []
      world := world, active, shape := rfl
      unique := by change (fs.map Member.id).Nodup; rw [slots.names]; exact cls.unique
      plain := cls.plain, slots, range := Nat.le_refl _, limit := index, frame := keep
      newer := by simp [Newer, ids]
      matchesPrefix := fun _ _ => rfl
      forest := .nil
      budget := by simp only [bill, List.nil_append]; omega }
  exact inside c.fail cur failure fun all => finish_body cls
    (fun returns => success (.node c cls.record cls.construct returns all)) failure

theorem CheckedList.initializes {ns left} (checked : CheckedList p allow ns left) :
    Initializes p allow ns left := by
  refine CheckedList.rec (motive_1 := fun n cost _ => Builds p allow n cost (Returns p n))
    (motive_2 := fun ns left _ => Initializes p allow ns left) ?_ ?_ ?_ checked
  · intro c kids cls _ ih r ok fail
    exact cls.builds ih r ok fail
  · intro _ _ _ _ cur _ finish
    exact finish (by simp) cur
  · intro _ _ _ _ _ _ first rest
    exact rest.cons first

/-- No checkpoints, execution bounds, queue assumptions or effect
certificates are supplied by the client. -/
theorem Verified.safe (h : Verified p) : Safe p false [] (initial p) := by
  cases h with
  | root c children allow entry helper link cls kids room guard =>
    exact from_main entry helper link (by omega) guard (cls.builds kids.initializes)

open RollbackTrace

theorem Verified.initial_invariant (h : Verified p) : LifetimeInvariant p [] (initial p) :=
  .initial h.safe

theorem lifetime_safety {mode : Policy} {s : State} (h : Verified p)
    (reachable : Reaches p mode (initial p) s) :
    ∃ w, Walk p mode (initial p) w s ∧ LifetimeInvariant p w s :=
  h.initial_invariant.reaches reachable

theorem Verified.prefix_safety {mode : Policy} {s : State} {w : List Event} (h : Verified p)
    (path : Walk p mode (initial p) w s) : LifetimeInvariant p w s :=
  h.safe.invariant path

theorem Verified.terminates (h : Verified p) (mode : Policy) :
    Acc (fun t s => Step p mode s t) (initial p) := h.safe.terminates mode

theorem Verified.rollback {mode : Policy} {o : Outcome} {w : List Event} (h : Verified p)
    (path : Walk p mode (initial p) w (.final o)) :
    ∃ members root seen waiting, CleanupOrder members root seen waiting w ∧
      ((o = .normal 0 ∧ waiting = []) ∨ o = abort) :=
  h.safe.rollback path

end Theseus.Lifetime
