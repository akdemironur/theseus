import Theseus.Library.Mini.PushAPI
import Theseus.Library.Mini.RelocateAPI

/-! Single-vector transition system. The state includes identities and
credits. A response records the value seen at return or the code seen by
the exception handler, before the caller discards it. -/
namespace Theseus.Library.Mini.History
open Logic

inductive Op
  | size
  | capacity
  | access (i : Nat)
  | reserve (move : Bool) (n : Int)
  | push (x : Item)
  | pop
  | clear

inductive Reply
  | returned (v : Value)
  | caught (code : Int)

structure Record where
  reply : Reply
  events : Word

def read (v : Value) : Record := ⟨.returned v,[]⟩
def ok (w : Word) : Record := ⟨.returned .unit,w⟩
def fail (code : Int) (w : Word) : Record := ⟨.caught code,w⟩

/-- Exactly the two operations which may need to copy into a new table. -/
inductive Copying (q : State) : Op → Nat → Option Item → Prop
  | reserve {n : Int} : n > q.cap → n ≤ limit → Copying q (.reserve false n) n.toNat none
  | push {x : Item} : q.size = q.cap → q.size < limit → Copying q (.push x) (Push.next q) (some x)

/-- The temporary is a fresh automatic. The argument records the count
of existing abstract slots so that event identities are precise. -/
def copyTemp (base : Nat) : Site := ⟨"d19",base+2+3⟩
def moveTemp (base : Nat) : Site := ⟨"d30",base+2⟩

inductive Step (base : Nat) : Op → State → Budget → State → Budget → Record → Prop
  | size {q b} : Step base .size q b q b (read (.num q.size))
  | capacity {q b} : Step base .capacity q b q b (read (.num q.cap))
  | access {q b i x} : State.Borrow q i x → Step base (.access i) q b q b (read (.loc x.loc))
  | pop {q b x} : Step base .pop (State.push q x) b q (counted b [x]) (ok (releases [x]))
  | clear {q b} : Step base .clear q b q.cleared (counted b q.items) (ok (releases q.items))
  | small {q : State} {b move} {n : Int} : n ≤ q.cap →
      Step base (.reserve move n) q b q b (ok [])
  | excessive {q b move} {n : Int} : n > limit →
      Step base (.reserve move n) q b q b (fail 73 [])
  | full {q : State} {b x} : q.size = limit → Step base (.push x) q b q b (fail 73 [])
  | fast {q : State} {b : Budget} {x : Item} : q.size < q.cap →
      b.allocations ≠ 0 → b.copies ≠ 0 →
      Step base (.push x) q b (q.push ⟨base+3,x.value⟩) (Append.nextBudget b) (ok [])
  | fastFail {q : State} {b x d code c} : q.size < q.cap → Copy.Refused b d code c →
      Step base (.push x) q b q c (fail code [])
  | table {op q n last} {b : Budget} : Copying q op n last → b.allocations = 0 →
      Step base op q b q b (fail 71 [])
  | copied {op q n last} {b : Budget} {u : State} {paid} :
      Copying q op n last → b.allocations ≠ 0 → Copy.Passed (b.spend .allocation) u.size paid →
      u.size = Grow.count q last → u.contents = Grow.desired q last → u.cap = n →
      Step base op q b u (counted paid q.items) (ok (releases q.items ++ [(copyTemp base).entry]))
  | copyFail {op q n last} {b : Budget} {u : State} {paid d code final} :
      Copying q op n last → b.allocations ≠ 0 →
      ((copyTemp base).entry :: releases u.items).Nodup → u.size < Grow.count q last →
      u.contents = q.contents.take u.size → Copy.Passed (b.spend .allocation) u.size paid →
      Copy.Refused paid d code final →
      Step base op q b q (counted final u.items) (fail code ((copyTemp base).entry :: releases u.items))
  | moveTable {q : State} {b : Budget} {n : Int} : n > q.cap → n ≤ limit → b.allocations = 0 →
      Step base (.reserve true n) q b q b (fail 71 [])
  | moveFail {q u : State} {b : Budget} {n : Int} : n > q.cap → n ≤ limit →
      b.allocations ≠ 0 → ¬Relocate.Enough b q.size → u.size = b.allocations.toNat-1 →
      u.size < q.size → u.contents = List.replicate u.size 0 →
      Step base (.reserve true n) q b q (counted (Relocate.pay b (u.size+1)) u.items)
        (fail 71 ((moveTemp base).entry :: releases u.items))
  | moved {q u : State} {b : Budget} {n : Int} : n > q.cap → n ≤ limit →
      Relocate.Enough b q.size → u.size = q.size → u.contents = q.contents → u.cap = n.toNat →
      Step base (.reserve true n) q b u (counted (Relocate.pay b (q.size+1)) q.items)
        (ok (releases q.items ++ [(moveTemp base).entry]))

variable {base : Nat} {a : Op} {q u : State} {b c : Budget} {r : Record}

theorem Step.rollback {code : Int} {w : Word} (h : Step base a q b u c (fail code w)) :
    u = q ∧ (code = 71 ∨ code = 72 ∨ code = 73) := by
  unfold fail at h
  cases h <;> first | exact ⟨rfl,by decide⟩ | (rename_i denied; cases denied <;> exact ⟨rfl,by decide⟩)

theorem Step.bound (h : Step base a q b u c r) : u.size ≤ q.size+1 := by
  cases h with
  | copied _ _ _ len _ _ => rw [len]; exact Grow.count_max _ _
  | moved _ _ _ len _ _ => omega
  | fast => rw [State.push_size]
  | pop => rw [State.push_size];omega
  | clear => exact Nat.zero_le _
  | _ => omega

theorem Step.legal (h : Step base a q b u c r) (ok : b.Legal) : c.Legal := by
  have passed {start end' : Budget} {n : Nat} (s : Copy.Passed start n end') (live : start.Legal) :
      end'.Legal := by
    induction s with
    | nil => exact live
    | step _ _ _ ih => exact ih ((live.spend _).spend _)
  have denied {start end' : Budget} {d : Nat} {code : Int} (s : Copy.Refused start d code end')
      (live : start.Legal) : end'.Legal := by
    cases s with
    | allocation => exact live
    | copy => exact live.spend _
  have pay {n : Nat} (le : (n : Int) ≤ b.allocations ∨ b.allocations < 0) :
      (Relocate.pay b n).Legal := by
    unfold Relocate.pay
    split
    · exact ok
    · simp only [Budget.Legal,Fits] at ok ⊢;omega
  cases h with
  | pop | clear => exact counted_legal ok _
  | fast => exact (ok.spend _).spend _
  | fastFail _ s => exact denied s ok
  | copied _ _ s _ _ _ => exact counted_legal (passed s (ok.spend _)) _
  | copyFail _ _ _ _ _ s d => exact counted_legal (denied d (passed s (ok.spend _))) _
  | moveFail _ _ nz no len _ _ =>
    unfold Relocate.Enough at no
    exact counted_legal (pay (by omega)) _
  | moved _ _ enough _ _ _ =>
    unfold Relocate.Enough at enough
    exact counted_legal (pay (by omega)) _
  | _ => exact ok

end Theseus.Library.Mini.History
