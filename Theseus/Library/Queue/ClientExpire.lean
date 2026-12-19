import Theseus.Library.Queue.ClientMethods

/-! The caller's output object can be younger than the queue. In that
case interleaved cleanup retires the output before invoking the queue's
implicit destructor. The later block exit skips all retired objects. -/

noncomputable section
namespace Theseus.Library.Queue.Client
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {d : Layout} {s : Site} {j n : Nat} {m out : Memory}
  {V : View} {γ : GName} {b : Block} {k : Code} {vs : Stack}

def remove (m : Memory) (j : Nat) :=
  {m with blocks := m.blocks.setIfInBounds j none}

theorem remove.dead (present : m.blocks[j]? = some (some b)) :
    (remove m j).blocks[j]? = some none := by
  have lt := (Array.getElem?_eq_some_iff.mp present).choose
  simp [remove, Array.setIfInBounds, lt]

theorem remove.other (i : Nat) (diff : i ≠ j) :
    (remove m j).blocks[i]? = m.blocks[i]? := by
  simp [remove,Ne.symm diff]

theorem Context.remove_live (h : Context d s j m) (live : V.live s n m) :
    V.live s n (remove m j) := by
  refine V.preserve live ?_ (V.range live).runtime
  intro i hi
  apply remove.other
  rintro rfl
  exact hi.elim h.away h.apart

theorem Context.remove_covers (ctx : Context d s j m) (present : m.blocks[j]? = some (some b)) :
    Covers s j (remove m j) := by
  intro i c hc
  by_cases diff : i = j
  · subst i
    simp [remove.dead present] at hc
  · rw [remove.other _ diff] at hc
    exact ctx.covers _ _ hc

theorem destroyScalar (simple : Simple b) (nz : j ≠ 0)
    (present : m.blocks[j]? = some (some b)) :
    To p (.live (.destroy "" (.loc ⟨j,0⟩) :: k) vs m) (.live k vs (remove m j)) := by
  obtain ⟨⟨auto,whole,elements,pending,fields⟩,kind,phase,owed⟩ := simple
  have lt := (Array.getElem?_eq_some_iff.mp present).choose
  have retire : Memory.retire m.blocks.size m.blocks j = m.blocks.setIfInBounds j none := by
    cases size : m.blocks.size with
    | zero => omega
    | succ _ => simp [Memory.retire,present,whole,elements,pending,fields]
  refine To.step (u := .live (.destroyMembers (.loc ⟨j,0⟩) :: k) vs m) ?_ ?_ ?_
  · change [autoDestroy p "" (.loc ⟨j,0⟩) k vs m] = _
    simp [autoDestroy,missingReplacement,present,owed,destroyObject,
      show "".isEmpty = true by rfl,Memory.implicitDestruction,Memory.storageAt,nz,
      phase,kind,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  · simp [RollbackTrace.observe,present,show "".isEmpty = true by rfl]
  refine To.step (u := .live (.endObject (.loc ⟨j,0⟩) :: k) vs m) ?_ rfl ?_
  · change [State.live (memberCode (.loc ⟨j,0⟩) m ++ k) vs m] = _
    simp [memberCode,Memory.memberActions,present,elements,fields,Memory.fieldActions]
  refine Segment.one ?_ rfl
  change [State.live k vs (m.finishDestruction (.loc ⟨j,0⟩))] = _
  simp [Memory.finishDestruction,present,auto,Memory.endRecord,Memory.expire,retire,remove]

def leftIds (d : Layout) (s : Site) (j : Nat) :=
  if d.outFirst then [j,s.base.block] else [s.base.block]

def survivors (d : Layout) (s : Site) (j : Nat) (m : Memory) : Memory :=
  ⟨m.blocks,[{owned := leftIds d s j},{}]⟩

structure Pending (d : Layout) (s : Site) (j : Nat) (m : Memory) : Prop where
  start : s.base.index = 0
  scopes : Scoped d s j m
  covers : Covers s j m
  dead : d.outFirst = false → m.blocks[j]? = some none

theorem Pending.cleaned (h : Pending d s j m) (gone : Destroyed s m out) :
    Reverse.Client.Footprint (survivors d s j out) (leftIds d s j) := by
  refine ⟨⟨[],rfl⟩,?_⟩
  intro i c hc
  change out.blocks[i]? = some (some c) at hc
  have outside : ¬s.ownsBlock i := by
    intro inside
    simp [gone.retired _ inside] at hc
  rw [gone.same _ outside] at hc
  obtain ⟨which,plain⟩ := (h.covers i c hc).resolve_left outside
  refine ⟨?_,plain.1⟩
  rcases which with eq|eq
  · subst i
    cases first : d.outFirst <;> simp [leftIds,first]
  · subst i
    cases first : d.outFirst
    · simp [h.dead first] at hc
    · simp [leftIds,first]

theorem Pending.leave (h : Pending d s j m) (gone : Destroyed s m out) :
    out.leave = (survivors d s j out).leave := by
  obtain ⟨names,sc⟩ := h.scopes
  have queueDead := gone.retired s.root ⟨Nat.le_refl _,by omega⟩
  have expired : ∀ (i : Nat), out.blocks[i]? = some none →
      Memory.retire out.blocks.size out.blocks i = out.blocks := by
    intro i dead
    cases out.blocks.size <;> simp [Memory.retire,dead]
  cases first : d.outFirst with
  | true =>
    simp [Memory.leave,gone.scopes,sc,order,first,queueDead,Memory.expire,
      expired _ queueDead,survivors,leftIds]
  | false =>
    have dead : out.blocks[j]? = some none := by
      by_cases inside : s.ownsBlock j
      · exact gone.retired _ inside
      · rw [gone.same _ inside,h.dead first]
    simp [Memory.leave,gone.scopes,sc,order,first,dead,queueDead,Memory.expire,
      expired _ dead,expired _ queueDead,survivors,leftIds]

end Theseus.Library.Queue.Client
