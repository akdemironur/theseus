import Theseus.Framework.Cleanup

/-! A pending registration belongs to a still-constructing object. The
reverse scan first skips untouched or already ended members, then sees
only *completed* children. A published child carries both its address
and its lifetime generation. None of these checks uses a cleanup trace. -/
namespace Theseus.Framework.Failure
open Logic RollbackTrace

def job (t : Ticket) : String × Value := (t.dtor,.loc t.addr)

def eligible (m : Memory) (xs : List Ticket) := RollbackTrace.Ready m xs

/-- The input here is the reverse declaration order. -/
inductive Completed (m : Memory) : List Theseus.Member → List Ticket → Prop where
  | nil : Completed m [] []
  | cons {f : Theseus.Member} {a : Addr} {b : Block} {d : String}
      (owned : f.isRef = false) (bound : f.binding = some a)
      (present : m.blocks[a.block]? = some (some b))
      (storage : b.storage = .member) (live : b.phase = .live)
      (named : b.destructor = some d) (explicit : d.isEmpty = false)
      (valid : a.block ≠ 0) (rest : Completed m fs ts) :
      Completed m (f :: fs) (⟨a,b.generation,d⟩ :: ts)

/-- Later slots have not started yet. An inner failed activation may
already have reached endObject. Neither kind issues a destructor. -/
inductive Pending (m : Memory) : List Theseus.Member → List Ticket → Prop where
  | skip {f : Theseus.Member} {a : Addr} {b : Block}
      (owned : f.isRef = false) (bound : f.binding = some a)
      (present : m.blocks[a.block]? = some (some b))
      (storage : b.storage = .member) (absent : b.destructor = none)
      (inactive : b.phase = .reserved ∨ b.phase = .ended)
      (rest : Pending m fs ts) : Pending m (f :: fs) ts
  | taken (ready : Completed m fs ts) : Pending m fs ts

variable {p : Program} {m out : Memory} {fs : List Theseus.Member} {ts : List Ticket}
    {a : Addr} {b : Block} {d : String}

theorem Completed.checked (h : Completed m fs ts) :
    m.fieldActions fs.reverse = ts.map job ∧ eligible m ts := by
  induction h with
  | nil => exact ⟨rfl,fun _ h => by cases h⟩
  | @cons _ _ f x c name owned bound present storage live named explicit valid rest ih =>
    refine ⟨?_,?_⟩
    · rw [List.map_cons,← ih.1]
      simp [Memory.fieldActions,job,owned,bound,present,named,guard]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | old
      · exact ⟨c,present,storage,live,rfl,named,explicit,valid⟩
      · exact ih.2 _ old

theorem Pending.checked (h : Pending m fs ts) :
    m.fieldActions fs.reverse = ts.map job ∧ eligible m ts := by
  induction h with
  | taken ready => exact ready.checked
  | skip owned bound present _ absent inactive _ ih =>
    refine ⟨?_,ih.2⟩
    rw [← ih.1]
    rcases inactive with reserved|ended <;>
      simp [Memory.fieldActions, List.filterMap_cons, *,guard] <;> rfl

structure Aborted (m : Memory) (a : Addr) (b : Block) (ts : List Ticket) : Prop where
  present : m.blocks[a.block]? = some (some b)
  active : b.phase = .constructing
  unpublished : b.destructor = none
  object : b.elements = none
  pending : Pending m b.fields.reverse ts

theorem Aborted.actions (h : Aborted m a b ts) :
    m.memberActions (.loc a) = ts.map job := by
  simp [Memory.memberActions,h.present,h.object]
  simpa using h.pending.checked.1

theorem Aborted.excluded (h : Aborted m a b ts) (t : Ticket) (mem : t ∈ ts) :
    t.addr.block ≠ a.block := by
  obtain ⟨u,present,_,live,_⟩ := h.pending.checked.2 t mem
  intro eq
  rw [eq,h.present] at present
  obtain rfl := Option.some.inj (Option.some.inj present)
  rw [h.active] at live
  contradiction

/-- A cleanup proof consumes exactly the named tickets. The explicit
destructor proof rechecks each receiver after the younger calls. -/
inductive Retire (p : Program) : List Ticket → Memory → Memory → Prop where
  | nil {u} : Retire p [] u u
  | cons {m mid out ts} {t : Ticket} (call : Dispose p t.dtor (.loc t.addr) m mid [.entered t])
      (more : Retire p ts mid out) : Retire p (t :: ts) m out

theorem Retire.drain (h : Retire p ts m out) :
    Drain p (ts.map job) m out (ts.map Event.entered) := by
  induction h with
  | nil => exact .nil
  | cons call _ ih => exact .cons call ih

/-- Resume the very same exception. The failed parent can only take
the member path. In particular no call of its destructor occurs here. -/
theorem Aborted.resume {k : Code} {vs : Stack} {ex : ExceptionObject}
    (h : Aborted m a b ts) (dispose : Retire p ts m out) :
    Segment p (.live (.propagate ex :: .drop :: .register d (.loc a) :: k) vs m)
      (.live (.propagate ex :: k) vs (out.finishDestruction (.loc a)))
      (ts.map Event.entered) :=
  (Segment.one rfl (show _ = [] from rfl)).trans (dispose.drain.members h.actions)

end Theseus.Framework.Failure
