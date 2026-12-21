import RecurrenceSource
import Theseus.Framework.Pure
import Theseus.Framework.Recurrence
import Theseus.Framework.SelectionMode

/-! Check both signed updates of the selected checksum loop.
The input to each trace is the old counter x, the old sum y and the
mathematical product z. The source does not evaluate that product.
Scaling the sum inequalities by two avoids any division rule. -/
namespace Theseus.Tests.ChecksumCertificate
open Framework Framework.VC Framework.Recurrence Framework.Pure Logic Logic.Indexed RecurrenceSource

def declaration := cpp_select% (select program_declarations (.free "reverse_checksum")
  (some "int (IntListNode *&) noexcept") (some "_Z16reverse_checksumRP11IntListNode"))
def site := cpp_select% (loopSite declaration 3)
def change := cpp_select% (generate site.statement)
def zero : Point := ⟨0,0⟩

theorem linked : Bound site ⟨``declaration,[3]⟩ 9 change :=
  ⟨rfl,rfl,rfl,rfl,of_decide_eq_true rfl⟩

/-- The first four rows bound x and z. The last two state 2y = z. -/
def rows : List Affine :=
  [⟨1,0,0,0⟩, ⟨-1,0,0,65534⟩, ⟨0,0,1,0⟩, ⟨0,0,-1,65534*65535⟩,
   ⟨0,2,-1,0⟩, ⟨0,-2,1,0⟩]

def countLo : Affine := ⟨1,0,0,2147483648+1⟩
def countHi : Affine := ⟨-1,0,0,2147483647-1⟩
def totalLo : Affine := ⟨2,2,0,2*(2147483648+1)⟩
def totalHi : Affine := ⟨-2,-2,0,2*(2147483647-1)⟩

variable {x y z : Int}

/-- Interpret only the two output rows, with no input assumptions. -/
theorem countFits (ctx : Pure.Valid ⟨x,y,z⟩ rows) : Fits (x+1) := by
  have lo := Linear.replay (goal := countLo) (t := .add (.cite 0) (.slack 2147483649))
    ctx (by decide)
  have hi := Linear.replay (goal := countHi) (t := .add (.cite 1) (.slack 2147418112))
    ctx (by decide)
  clear ctx
  simp only [Affine.Holds, Affine.eval, countLo, countHi] at lo hi
  unfold Fits
  omega

/-- The second assignment reads the updated counter. Both sides of
the recurrence equality have explicit positions in the immutable rows. -/
theorem totalFits (ctx : Pure.Valid ⟨x,y,z⟩ rows) : Fits (y+(x+1)) := by
  have lo := Linear.replay (goal := totalLo)
    (t := .add (.add (.mul 2 (.cite 0)) (.add (.cite 2) (.cite 4))) (.slack 4294967298))
    ctx (by decide)
  have hi := Linear.replay (goal := totalHi)
    (t := .add (.add (.mul 2 (.cite 1)) (.add (.cite 3) (.cite 5))) (.slack 65534))
    ctx (by decide)
  clear ctx
  simp only [Affine.Holds, Affine.eval, totalLo, totalHi] at lo hi
  unfold Fits
  omega

variable {k : Nat} {u : Point}

theorem productBounds (bound : k < 65535) :
    0 ≤ (k : Int)*(k+1) ∧ (k : Int)*(k+1) ≤ 65534*65535 :=
  ⟨Int.mul_nonneg (by omega) (by omega),
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)⟩

theorem premises (inv : change.pair.Closed zero k u) (bound : k < 65535) :
    Pure.Valid ⟨u.x,u.y,(k : Int)*(k+1)⟩ rows ∧ Fits u.x ∧ Fits u.y := by
  have hx : u.x = 0 + 1 * k := inv.count
  have eq : 2*(u.y-0) = 2*(k : Int)*(1*0+1) + 1*1*k*((k : Int)-1) := inv.sum
  have hy : 2*u.y = (k : Int)*(k+1) := by grind only
  obtain ⟨lo,hi⟩ := productBounds bound
  simp only [Pure.Valid, rows, List.forall_mem_cons, Affine.Holds,
    Affine.eval, Fits]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,List.forall_mem_nil _⟩,?_⟩ <;> omega

theorem safe (inv : change.pair.Closed zero k u) (bound : k < 65535) : change.pair.Safe u := by
  obtain ⟨ctx,hx,hy⟩ := premises inv bound
  refine ⟨hx,hy,?_,countFits ctx,trivial,?_⟩
  · change Fits 1
    unfold Fits
    decide
  · change Fits (u.y + (1*(u.x+1)+0))
    rw [Int.one_mul,Int.add_zero]
    exact totalFits ctx

theorem executed {slots : Slots} {m : Memory} (inv : change.pair.Closed zero k u)
    (bound : k < 65535) (live : slots.Live change.pair u m) :
    site.statement = change.loop ∧ ∃ out,
      slots.Effect program change.pair change.pair.code u (change.pair.step u) m out ∧
      change.pair.Closed zero (k+1) (change.pair.step u) :=
  linked.apply inv live (safe inv bound)

end Theseus.Tests.ChecksumCertificate
