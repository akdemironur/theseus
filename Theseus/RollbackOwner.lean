import Theseus.RollbackPrefix

namespace Theseus.RollbackTrace
open Memory

variable {p : Program} {mode : Policy} {parent : Addr} {owner : Block}
  {held : Nat → Prop} {tail k : Code} {old : ExceptionObject} {xs : List Ticket}
  {m : Memory} {vs : Stack} {guard : Code}

/-- A field uses its own child block. The invariant follows from the
adoptions, with no post hoc freshness assumption at dispatch. -/
theorem Building.children
    (h : Building p mode parent owner start later done k vs m) :
    ∀ x ∈ done, parent.block < x.addr.block := by
  induction h with
  | beginOwner => simp
  | quiet _ _ _ _ _ ih => exact ih
  | adopt _ _ _ _ child _ _ _ _ _ _ ih =>
    intro x mem
    rcases List.mem_append.mp mem with prior | here
    · exact ih _ prior
    · obtain rfl := List.mem_singleton.mp here
      exact child

/-- The object at the final owner instruction is the original failed
owner, including its original generation and constructing phase. Actual
destructor and retirement steps intervene between the two lookups. -/
theorem Episode.before_release
    (h : Episode p mode held parent old tail k vs m result)
    (code : k = xs.map Ticket.instr ++ .endObject (.loc parent) :: .propagate old :: tail)
    (q : Queue held m xs) (lock : held parent.block)
    (distinct : ∀ x ∈ xs, parent.block < x.addr.block)
    (root : m.blocks[parent.block]? = some (some owner))
    (completed : result = some dead) :
    ∃ before : Memory, before.blocks[parent.block]? = some (some owner) ∧
      Walk p mode (.live k vs m) (xs.map Event.entered)
        (.live (.endObject (.loc parent) :: .propagate old :: tail) vs before) ∧
      before.finishDestruction (.loc parent) = dead := by
  induction h generalizing xs with
  | finish =>
    cases xs with
    | nil => exact ⟨_, root, .refl, Option.some.inj completed⟩
    | cons => simp [Ticket.instr] at code
  | escape => contradiction
  | next call body _ ih =>
    cases xs with
    | nil => simp at code
    | cons x xs =>
      simp only [List.map_cons, List.cons_append, Ticket.instr, List.cons.injEq,
        Instr.destroy.injEq, Value.loc.injEq] at code
      rcases code with ⟨⟨rfl, rfl⟩, rfl⟩
      have active := q.active x (.head _)
      have guarded := q.locked x (.head _)
      have ne := Nat.ne_of_lt (distinct x (.head _))
      obtain ⟨enter, run, _, remain⟩ := q.returned call body
      obtain ⟨_, ⟨b, hb, shape, _⟩, frame⟩ :=
        call.enter guarded active (q.leaves x (.head _))
      have edit := body.run.2
      obtain ⟨_, _, _, _, _, _, _, nz⟩ := active
      have done := finish_member_spec (edit.keep guarded hb) shape.1 nz .uninit
      have preserve := (done.2.2.1 parent.block ne).trans
        (edit.keep lock (frame parent.block lock ne _ root))
      obtain ⟨before, present, rest, release⟩ :=
        ih rfl remain (fun y mem => distinct y (.tail _ mem)) preserve completed
      exact ⟨before, present, enter.trans (run.trans rest), release⟩

theorem Building.owner_preserved
    (built : Building p mode parent owner start later done (.propagate old :: guard) vs m)
    (g : FailureGuard parent guard tail) (waiting : ∀ f ∈ later, Reserved m f)
    (lock : held parent.block) (members : ∀ t ∈ done, held t.addr.block)
    {issued : Code} {stack : Stack} {store : Memory}
    (descent : Steps p mode 2 (.live (.propagate old :: guard) vs m) (.live issued stack store))
    (exec : Episode p mode held parent old tail issued stack store (some dead)) :
    ∃ before : Memory, before.blocks[parent.block]? = some (some owner) ∧
      Walk p mode start (done.map Event.adopted ++ done.reverse.map Event.entered)
        (.live (.endObject (.loc parent) :: .propagate old :: tail) vs before) ∧
      before.finishDestruction (.loc parent) = dead := by
  have checkpoint := (built.invariant.2.descent_iff waiting g).mp descent
  cases checkpoint
  obtain ⟨walk, ready, unique⟩ := built.rollback g waiting
  have q : Queue held m done.reverse :=
    ⟨ready, built.leaves, fun t mem => members t (List.mem_reverse.mp mem), unique⟩
  obtain ⟨before, present, suffix, eq⟩ := exec.before_release rfl q lock
    (fun t mem => built.children t (List.mem_reverse.mp mem)) built.invariant.2.root rfl
  exact ⟨before, present, walk.trans suffix, eq⟩

end Theseus.RollbackTrace
