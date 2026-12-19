import Theseus.Library.Mini.HistoryClientFrame

/-! Independent client of both the local-object rules and the history
interface. The capacity starts at two after two lvalue pushes. -/
namespace Theseus.Library.Mini.History
open Logic Logic.Indexed Iris Iris.BI Caller
local bi (IProp CppGF)

def output (lines : List Line) : Int := Int.ofNat (lines.foldl update 2)
def demand (n : Nat) := 95 + slots 2 n + 2*n

variable {p : Program} {c : Views} {g : File} {a : Input} {borrow : Append.SourceView}
  {pos : String} {lines : List Line}

theorem complete (entry : Entry p g a lines pos) (ok : Valid g a)
    (valid : ∀ l ∈ lines, l.valid) (room : demand lines.length ≤ 2^31)
    (calls : Caller.Spec p c) (spec : Spec p c.v c.pv borrow) :
    Complete p (output lines) := by
  intro γ Φ last
  rw [entry]
  apply To.wp Arguments.block
  refine BIBase.Entails.trans of_scalar ?_
  refine BIBase.Entails.trans (heap.transport (m := {}) (out := ({} : Memory).enter)
    (fun _ _ present => present) rfl) ?_
  simp only [main,List.map_append,List.append_assoc,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append]
  apply start calls ok
  intro d m h bound x y
  have ⟨ord,safe',_⟩ := safe g lines pos m
  refine fill calls ok h x y (k := .exec (save g) :: suffix g lines pos) ord safe' bound ?_
  intro q u word initial pair size
  obtain ⟨item,view,_⟩ := pair.first
  apply Saved.captureFirst calls ok initial view ord (by omega)
  intro mid saved growth
  unfold demand at room
  refine history spec ok valid saved (by rw [pair.size]; omega) ?_
  intro out r budget rs live same legal trace
  have bound := trace.growth
  have cap : (r.cap : Int) = output lines := by
    rw [trace.capacity,pair.capacity];rfl
  obtain ⟨cost,change,limit⟩ := trace.cost
  have size' := change.added.size
  rw [List.length_map,pair.size] at bound limit
  rw [← same]
  apply returnCapacity calls ok live (by omega)
  intro final current step
  apply close calls current legal (by omega)
  rw [cap]
  exact last

theorem verify (entry : Entry p g a lines pos) (ok : Valid g a)
    (valid : ∀ l ∈ lines, l.valid) (room : demand lines.length ≤ 2^31)
    (calls : Caller.Spec p c) (spec : Spec p c.v c.pv borrow) :
    VerifiedMain p (· = output lines) (fun _ => False) :=
  (complete entry ok valid room calls spec).verified

end Theseus.Library.Mini.History
