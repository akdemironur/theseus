import Theseus.Library.Ring.Back
import Theseus.Library.Ring.RotateRules

/-! Physical observations on the borrowed range. Updating either
metadata word preserves the data pointer, capacity, receiver and
all integer arguments and backing elements. -/
namespace Theseus.Library.Ring
open Logic Logic.Indexed Circular

structure Site extends Indices where
  data : Addr
  dataGen : Nat
  popper : Addr
  base : Addr
  gen : Nat
  frontLimit : front.block ≠ limit.block
  usedLimit : used.block ≠ limit.block

structure Layout (s : Site) (m : Memory) (b : Block) extends Counts.Layout s.toCounts m b where
  front : Counts.binding b headId s.front
  data : Counts.binding b dataId s.data

structure Ready (s : Site) (m : Memory) (q : Buffer Int) (b c u : Block) : Prop where
  layout : Layout s m b
  index : Slot m s.front c s.frontGen .ulong .live (.num q.head)
  size : Slot m s.used u s.usedGen .ulong .live (.num q.count)
  cap : ∃ z, Slot m s.limit z s.limitGen .ulong .live (.num q.capacity)
  data : ∃ z, Slot m s.data z s.dataGen (.ptr .int) .live (.ptr s.base)
  range : Range m s.base q.capacity

structure Readable (s : Site) (m : Memory) (q : Buffer Int) (b : Block) : Prop where
  receiver : Receiver m s.loc b ringName
  direct : b.arraySite = none
  index : Word m b headId q.head
  size : Word m b sizeId q.count
  cap : Word m b capacityId q.capacity
  data : Data m b s.base
  range : Range m s.base q.capacity

variable {s : Site} {m out : Memory} {q : Buffer Int} {b c u : Block}
  {d a : Addr} {g j n : Nat} {arg : Method.Arg} {v w : Value} {t ty : Ty}

theorem word_other {f : Block} {k : Nat} (slot : Slot m d c g .ulong .live v)
    (target : Slot m a f k t .live w) (ne : t ≠ .ulong) (x : Value) :
    Slot (put m d c x) a f k t .live w := by
  have different : d.block ≠ a.block := by
    intro eq
    have same := slot.present
    rw [eq,target.present] at same
    cases Option.some.inj (Option.some.inj same)
    exact ne (Option.some.inj (target.ty.symm.trans slot.ty))
  exact target.transport (by simp [put,different]) slot.runtime

theorem word_separate {f : Block} {k : Nat} (slot : Slot m d c g .ulong .live v)
    (target : Slot m a f k t .live w) (ne : d.block ≠ a.block) (x : Value) :
    Slot (put m d c x) a f k t .live w :=
  target.transport (by simp [put,ne]) slot.runtime

theorem word_binding {name : String} (h : Counts.binding b name a)
    (slot : Slot m a c g .ulong .live (.num n)) : Word m b name n := by
  obtain ⟨f,hf,fd⟩ := h
  exact ⟨f,a,c,g,hf,fd,slot⟩

theorem Ready.read (r : Ready s m q b c u) : Readable s m q b := by
  obtain ⟨f,hf,fd⟩ := r.layout.data
  obtain ⟨z,data⟩ := r.data
  exact ⟨r.layout.receiver,r.layout.self,word_binding r.layout.front r.index,
    word_binding r.layout.used r.size,word_binding r.layout.limit r.cap.choose_spec,
    ⟨f,s.data,z,s.dataGen,hf,fd,data⟩,r.range⟩

theorem Readable.transport (r : Readable s m q b)
    (prior : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : Readable s out q b := by
  have keep : ∀ {name n}, Word m b name n → Word out b name n := by
    rintro name n ⟨f,d,c,g,hf,fd,slot⟩
    exact ⟨f,d,c,g,hf,fd,slot.transport
      (prior _ (Array.getElem?_eq_some_iff.mp slot.present).choose) rt⟩
  obtain ⟨f,d,c,g,hf,fd,slot⟩ := r.data
  obtain ⟨z,present,facts⟩ := r.range.allocated
  exact ⟨{r.receiver with
    present := (prior _ (Array.getElem?_eq_some_iff.mp r.receiver.present).choose).trans
      r.receiver.present
    runtime := rt},r.direct,keep r.index,keep r.size,keep r.cap,
    ⟨f,d,c,g,hf,fd,slot.transport (prior _ (Array.getElem?_eq_some_iff.mp slot.present).choose) rt⟩,
    ⟨r.range.nz,⟨z,(prior _ (Array.getElem?_eq_some_iff.mp present).choose).trans present,facts⟩,rt⟩⟩

theorem Readable.inside (r : Readable s m q b) :
    Readable s (nested s.loc arg m n) q b := by
  have raw : Readable s (Method.body ringName s.loc arg m) q b :=
    r.transport (fun _ lt => Method.prior (cls := ringName) (a := s.loc) (arg := arg) lt)
      (Method.runtime r.receiver.runtime)
  exact raw.transport (fun _ lt => Object.holes_at lt n) raw.receiver.runtime

/-- Metadata immediately before the assignment through back_(). -/
def prepare (q : Buffer Int) : Buffer Int :=
  if q.count = q.capacity then {q with head := slot q.capacity q.head 1}
  else {q with count := q.count+1}

def edit (s : Site) (m : Memory) (q : Buffer Int) (c u : Block) : Memory :=
  if q.count = q.capacity then shifted m s.front c q.capacity q.head
  else put m s.used u (.num (q.count+1 : Nat))

theorem Ready.edited (r : Ready s m q b c u) :
    Readable s (edit s m q c u) (prepare q) b := by
  obtain ⟨f,hf,fd⟩ := r.layout.data
  obtain ⟨z,data⟩ := r.data
  have cap := r.cap.choose_spec
  unfold edit prepare
  split
  · let v := Value.num (slot q.capacity q.head 1)
    exact ⟨r.layout.receiver.afterWord r.index v,r.layout.self,
      word_binding r.layout.front (r.index.after (w := v) trivial),
      word_binding r.layout.used (word_separate r.index r.size s.separate v),
      word_binding r.layout.limit (word_separate r.index cap s.frontLimit v),
      ⟨f,s.data,z,s.dataGen,hf,fd,word_other r.index data (by decide) v⟩,
      (Changes.write (W := fun _ => True) r.index v trivial).range r.range⟩
  · let v := Value.num (q.count+1 : Nat)
    exact ⟨r.layout.receiver.afterWord r.size v,r.layout.self,
      word_binding r.layout.front (word_separate r.size r.index s.separate.symm v),
      word_binding r.layout.used (r.size.after (w := v) trivial),
      word_binding r.layout.limit (word_separate r.size cap s.usedLimit v),
      ⟨f,s.data,z,s.dataGen,hf,fd,word_other r.size data (by decide) v⟩,
      (Changes.write (W := fun _ => True) r.size v trivial).range r.range⟩

theorem Ready.retain (r : Ready s m q b c u) {z : Block}
    (slot : Slot m a z g .int .live v) : Slot (edit s m q c u) a z g .int .live v := by
  unfold edit
  split
  · exact word_other r.index slot (by decide) _
  · exact word_other r.size slot (by decide) _

theorem edit_size : (edit s m q c u).blocks.size = m.blocks.size := by
  unfold edit
  split <;> simp [shifted,put]

def last (q : Buffer Int) : Nat := slot q.capacity q.head (q.count-1)

theorem prepare_fits (head : q.head < q.capacity) (count : q.count ≤ q.capacity)
    (limit : q.capacity ≤ 2^32) :
    0 < (prepare q).capacity ∧ 0 < (prepare q).count ∧
    (prepare q).head + (prepare q).count < 2^64 := by
  have pos : 0 < q.capacity := by omega
  have next := slot_bound pos q.head 1
  unfold prepare
  split <;> simp only <;> omega

theorem prepare_target (q : Buffer Int) (x : Int) :
    Model.push q x = {prepare q with cells := q.cells.set (last (prepare q)) x} := rfl

end Theseus.Library.Ring
