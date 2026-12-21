import RecurrenceSource
import Theseus.Framework.DispatchMode
import Theseus.Framework.SelectionMode

/-! Use the same generated library module as RecurrenceCases. Select the
declaration, actual loop body and two checked additions independently.
The preceding pointer manipulations remain a separate obligation. -/
namespace Theseus.Tests.DispatchChecksum
open Framework Framework.VC Framework.Recurrence Logic Logic.Indexed RecurrenceSource

def declaration := cpp_select% (select program_declarations (.free "reverse_checksum")
  (some "int (IntListNode *&) noexcept") (some "_Z16reverse_checksumRP11IntListNode"))
def site := cpp_select% (loopSite declaration 3)
def change := cpp_select% (generate site.statement)
def zero : Point := ⟨0,0⟩

theorem linked : Bound site ⟨``declaration,[3]⟩ 9 change :=
  ⟨rfl,rfl,rfl,rfl,of_decide_eq_true rfl⟩

theorem shifted (p : Point) :
    (change.pair.step p).y = p.y + (change.pair.input.a*p.x + change.pair.intercept) := by
  cpp_pure []

variable {k : Nat} {u : Point}

theorem formula (h : change.pair.Closed zero k u) :
    u.x = k ∧ 2*u.y = (k : Int)*(k+1) := by
  have count : u.x = 0 + 1 * k := h.count
  have total : 2 * (u.y - 0) = 2 * (k : Int) * (1*0+1) +
      1 * 1 * k * ((k : Int)-1) := h.sum
  constructor
  · cpp_pure [count]
  · simp (config := {maxSteps := 64}) only [Int.sub_zero,Int.mul_zero,Int.zero_add,
      Int.mul_one,Int.one_mul] at total
    cpp_pure [total]

theorem safe (h : change.pair.Closed zero k u) (bound : k < 65535) :
    change.pair.Safe u := by
  obtain ⟨hx,hy⟩ := formula h
  have cap : (k : Int)*(k+1) ≤ 65534*65535 := by cpp_pure [bound]
  have nonnegative : 0 ≤ (k : Int)*(k+1) := by cpp_pure []
  have lower : 0 ≤ u.y := by cpp_pure [hy,nonnegative]
  have upper : u.y ≤ 2147385345 := by cpp_pure [hy,cap]
  refine ⟨?_,?_,?_,?_,trivial,?_⟩
  · cpp_pure [hx,bound]
  · cpp_pure [lower,upper]
  · change Fits 1
    cpp_pure []
  · change Fits (u.x + 1)
    cpp_pure [hx,bound]
  · rw [shifted]
    change Fits (u.y + (1*u.x+1))
    cpp_pure [hx,lower,upper,bound]

theorem executed {slots : Slots} {m : Memory} (h : change.pair.Closed zero k u)
    (bound : k < 65535) (live : slots.Live change.pair u m) :
    site.statement = change.loop ∧ ∃ out,
      slots.Effect program change.pair change.pair.code u (change.pair.step u) m out ∧
      change.pair.Closed zero (k+1) (change.pair.step u) :=
  linked.apply h live (safe h bound)

theorem overflow : ¬Fits ((65536 : Int)*65537/2) := by unfold Fits; decide

end Theseus.Tests.DispatchChecksum
