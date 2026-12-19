import Theseus.Framework.GuardedMode
import Theseus.Library.Queue.Mutation
import Theseus.Library.QueueArithmetic

namespace Theseus.Applications.Bounded
open Logic Logic.Indexed Library Library.Queue Library.Circular Framework

def insert := cpp_select% (definition library pushName)
def takeOut := cpp_select% (definition library popName)
def observe := cpp_select% (definition library sizeName)

variable {p : Program} {s : Site} {q : Buffer Int} {n g j : Nat}
  {xs : List Int} {x y : Int} {a : Addr} {arg : Method.Arg}

theorem object (h : Ready m s q) : Method.Direct m s.loc s.header cls :=
  ⟨by have := h.layout.borrowed; change s.root ≠ 0; omega,
    h.layout.header,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,h.runtime⟩

theorem projection (h : Ready m s q) (name : arg.distinct) (f : Field) :
    Located m cls s.loc arg f.id (f.addr s) (f.image s q) 0 f.ty (f.value s q) := by
  refine ⟨ReceiverField.inside (object h) (member := f.binding s) ?_ rfl name,
    h.fields f,by cases f <;> intro e <;> cases e⟩
  cases f <;> rfl

theorem length (link : Header.Linked library p) (h : Ready m s q)
    (rep : Represents q n xs) :
    MethodRun (observe.link link) s.loc .none m (retired m 1) (.num xs.length) := by
  have count := projection h (arg := .none) trivial .count
  rw [← rep.count]
  cpp_guard_invoke (object h)
  cpp_guard_run

theorem full (link : Header.Linked library p) (h : Ready m s q)
    (rep : Represents q n xs) (atLimit : xs.length = n) (x : Int) :
    MethodRun (insert.link link) s.loc (.val insert.argument x) m (retired m 2) (.num 0) := by
  have name : (Method.Arg.val insert.argument x).distinct := by
    simp only [Method.Arg.distinct]; decide
  have count := projection h name .count
  have capacity := projection h name .capacity
  have := rep.count
  have := rep.capacity
  cpp_guard_invoke (object h)
  cpp_guard_run

theorem empty (link : Header.Linked library p) (h : Ready m s q)
    (rep : Represents q n []) (target : Slot m a c j .int .live (.num y)) :
    MethodRun (takeOut.link link) s.loc (.ref takeOut.argument a) m (retired m 1) (.num 0) := by
  have name : (Method.Arg.ref takeOut.argument a).distinct := by
    simp only [Method.Arg.distinct]; decide
  have count := projection h name .count
  have := rep.count
  simp at this
  cpp_guard_invoke (object h)
  · exact ⟨c,target.element⟩
  cpp_guard_run

theorem accept (link : Header.Linked library p) (h : Ready m s q)
    (rep : Represents q n xs) (limit : n ≤ 1073741824) (room : xs.length < n)
    (cell : Slot m (s.cell (slot q.capacity q.head q.count)) b g .int .live (.num y))
    (scalar : b.elements = none) (x : Int) :
    MethodRun (insert.link link) s.loc (.val insert.argument x) m (pushAfter m s q b x) (.num 1) := by
  have name : (Method.Arg.val insert.argument x).distinct := by
    simp only [Method.Arg.distinct]; decide
  have count := projection h name .count
  have capacity := projection h name .capacity
  have data := projection h name .data
  have head := projection h name .head
  have after := projection (h.filled b x) name .count
  have runtime := h.runtime
  have := rep.count
  have := rep.capacity
  obtain ⟨add,rem,index,inc⟩ := rep.push_arithmetic limit room
  cpp_guard_invoke (object h)
  cpp_guard_run

theorem remove (link : Header.Linked library p) (h : Ready m s q)
    (rep : Represents q n (x::xs)) (limit : n ≤ 1073741824)
    (cell : Slot m (s.cell q.head) b g .int .live (.num x)) (scalar : b.elements = none)
    (target : Slot m a c j .int .live (.num y)) (outside : s.outside a) :
    MethodRun (takeOut.link link) s.loc (.ref takeOut.argument a) m
      (popAfter m s q a c x) (.num 1) := by
  have name : (Method.Arg.ref takeOut.argument a).distinct := by
    simp only [Method.Arg.distinct]; decide
  have count := projection h name .count
  have data := projection h name .data
  have head := projection h name .head
  have := rep.count
  simp at this
  have limitCount := rep.bound
  simp at limitCount
  obtain ⟨_,add,rem,dec⟩ := rep.pop_arithmetic limit (by simp)
  have copied := h.frame outside c (.num x)
  have head' := projection copied name .head
  have capacity' := projection copied name .capacity
  have count' := projection copied.advanced name .count
  cpp_guard_invoke (object h)
  · exact ⟨c,target.element⟩
  cpp_guard_run
  · change Fits (↑q.count - 1); unfold Fits; omega
  · change (↑q.count : Int)-1 = ↑(q.count-1 : Nat); omega

end Theseus.Applications.Bounded
