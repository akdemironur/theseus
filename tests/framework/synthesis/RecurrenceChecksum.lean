import RecurrenceCases
import Theseus.Applications.ChainAccess

/-! Couple the synthesized recurrence to the two chains of IntList.Turn.
The processed nodes index the recurrence. Their original identities and
payloads are retained, including when several payloads are equal. -/
namespace Theseus.Tests.RecurrenceChecksum
open Framework Framework.Recurrence Logic Logic.Indexed Library Library.IntList
open RecurrenceCases

structure Index where
  todo : List Node
  done : List Node
  value : Point

def start (all : List Node) : Index := ⟨all,[],RecurrenceCases.zero⟩

inductive Move : Index → Index → Prop where
  | next {x : Node} {xs ys : List Node} {u : Point} :
      Move ⟨x::xs,ys,u⟩ ⟨xs,x::ys,checksum.pair.step u⟩

structure Balance (all : List Node) (a : Index) : Prop where
  identity : a.todo.reverse ++ a.done = all.reverse
  count : checksum.pair.Closed RecurrenceCases.zero a.done.length a.value

def answer (all : List Node) :=
  let n := (all.length : Int)
  n * (n+1) / 2

/-- The guard consumes zero slots, a continuing body one. The terminal
test is part of this recursion. The body charge will be verified from
the reservation and retirement of node, independently of termination. -/
def slots : List Node → Nat
  | [] => 0
  | _::rest => 0 + 1 + slots rest

variable {a b : Index} {x : Node} {xs ys all : List Node} {u : Point}

theorem cost (xs : List Node) : slots xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [slots,ih,Nat.add_comm]

theorem initial (all : List Node) : Balance all (start all) :=
  ⟨List.append_nil _,checksum.pair.initial _⟩

theorem Balance.preserve (h : Balance all a) (step : Move a b) : Balance all b := by
  cases step with
  | @next x xs ys u =>
    exact ⟨(reverse_progress x xs ys).symm.trans h.identity,checksum.pair.preserve h.count⟩

theorem Balance.split (h : Balance all a) : a.todo.length + a.done.length = all.length := by
  simpa using congrArg List.length h.identity

theorem Balance.members (h : Balance all a) (j : Nat) :
    inside all j ↔ inside a.todo j ∨ inside a.done j := by
  rw [← inside_reverse,← h.identity,inside_append,inside_reverse]

theorem Balance.limit (h : Balance all ⟨x::xs,ys,u⟩) (bound : all.length ≤ 65535) :
    ys.length < 65535 := by
  have size : xs.length + 1 + ys.length = all.length := h.split
  omega

theorem Balance.extend (h : Balance all a) (go : !a.todo.isEmpty)
    (bound : all.length ≤ 65535) :
    ∃ b, Move a b ∧ Balance all b ∧ b.todo.length < a.todo.length ∧
      slots a.todo = 0 + 1 + slots b.todo ∧ checksum.pair.Safe a.value := by
  rcases a with ⟨_|⟨x,xs⟩,ys,u⟩
  · cases go
  exact ⟨_,.next,h.preserve .next,Nat.lt_succ_self _,rfl,checksumSafe h.count (h.limit bound)⟩

theorem Balance.finish (h : Balance all a) (stop : a.todo = []) :
    a.done = all.reverse ∧ a.value = ⟨all.length,answer all⟩ ∧ slots a.todo = 0 := by
  have done : a.done = all.reverse := by simpa [stop] using h.identity
  have size : a.done.length = all.length := by simp [done]
  obtain ⟨x,y⟩ := checksumFormula h.count
  rw [size] at x y
  have sum : a.value.y = answer all := by
    dsimp only [answer]
    rw [← y]
    omega
  exact ⟨done,by rw [← x,← sum],by rw [stop]; rfl⟩

/-- The reference head denotes the head slot of a live IntList. prev,
count and sum are caller-supplied live slots outside that entire list.
The loop proof starts after their initialization. -/
structure Env (all : List Node) where
  site : Site
  prev : Addr
  gen : Nat
  vars : Slots
  prevOutside : ¬ footprint site all prev.block
  varsOutside : ∀ j, vars.writes j → ¬ footprint site all j
  distinct : ¬ vars.writes prev.block

def Env.writes (e : Env all) (j : Nat) :=
  footprint e.site all j ∨ j = e.prev.block ∨ e.vars.writes j

structure At (e : Env all) (a : Index) (m : Memory) : Prop where
  turn : Turn m e.site a.todo a.done
  null : Guarded m
  head : m.lookup "d14" = .ok (.loc e.site.field)
  prev : m.lookup "d15" = .ok (.loc e.prev)
  saved : ∃ b, Slot m e.prev b e.gen ptrTy .live (.ptr (top a.done))
  locals : e.vars.Live checksum.pair a.value m

theorem enter {e : Env all} {m : Memory} (ready : Ready m e.site all) (null : Guarded m)
    (head : m.lookup "d14" = .ok (.loc e.site.field)) (prev : m.lookup "d15" = .ok (.loc e.prev))
    (saved : ∃ b, Slot m e.prev b e.gen ptrTy .live (.ptr .null))
    (init : e.vars.Live checksum.pair RecurrenceCases.zero m) : At e (start all) m :=
  ⟨ready.turn,null,head,prev,saved,init⟩

theorem stale {e : Env all} {m : Memory} (state : At e a m) {b : Block}
    (present : m.blocks[e.prev.block]? = some (some b)) (changed : b.generation ≠ e.gen) :
    False := by
  obtain ⟨c,slot⟩ := state.saved
  cases Option.some.inj (Option.some.inj (present.symm.trans slot.present))
  exact changed slot.gen

theorem wrongTerminal : slots [] ≠ 1 := by decide

end Theseus.Tests.RecurrenceChecksum
