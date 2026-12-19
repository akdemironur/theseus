import Theseus.Applications.Series.Chain
import Theseus.Applications.Series.Outcome

/-! The open caller receives two operation contracts. First install
the shared source objects and save a pointer. The sequence may retire its
target. No subsequent step dereferences it. All source and pointer rights
are still needed when the caller exits. -/
noncomputable section
namespace Theseus.Applications.Series
open Library Mini Mini.Caller Mini.History Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def entry (p : Program) (g : File) (a : Input) (lines : List Line) (pos : String)
    (probe : Option Probe) :=
  initial p = .live [.exec (.block (prologue g a ++ pushes g ++ [save g] ++
      commands (script g.vector lines) ++ after g pos probe)),.endCall "main" .int] [] {}

def result (lines : List Line) (probe : Option Probe) :=
  observed (output lines) (lines.foldl surviving 2) probe

def rest (g : File) (lines : List Line) (pos : String) (probe : Option Probe) :=
  code (script g.vector lines) (finalCode g pos probe)

variable {p : Program} {c : Views} {g : File} {a : Input} {d : Owners} {q : Mini.State}
  {m : Memory} {γ : GName} {ptr : Saved} {w : Word} {Φ : Post}
  {borrow : Append.SourceView} {pos : String} {probe : Option Probe} {lines : List Line}

theorem regular (g : File) (lines : List Line) (pos : String) (probe : Option Probe) :
    Object.Ordinary (rest g lines pos probe) ∧ Safe (rest g lines pos probe) := by
  constructor
  · apply ordinary
    cases probe <;> exact fun _ _ => rfl
  · unfold rest code
    generalize commands _ = ss
    induction ss with
    | nil => cases probe <;> exact fun _ => rfl
    | cons _ _ ih => exact ih

theorem resume (spec : History.Spec p c.v c.pv borrow)
    (calls : Caller.Spec p c) (ok : Valid g a) (valid : ∀ l ∈ lines, l.valid)
    (h : Frame c g d (some ptr) q m)
    (room : m.blocks.size + slots q.size lines.length + 2*q.size + 5 + extra probe ≤ 2^31)
    (fits : admitted probe)
    (last : released p γ (observed (Int.ofNat (lines.foldl update q.cap)) (lines.foldl surviving q.size) probe) Φ) :
    heap γ m ∗ c.loan γ d q (unlimited 1) ∗ d.sources c γ q.plan ∗ ptr.rights γ ⊢
      wp p (.live (rest g lines pos probe) [] m) w Φ := by
  have ready : Ready c.v c.pv d.site m q (unlimited 1) :=
    ⟨h.valid,h.plan,by unfold Budget.Legal unlimited Fits; decide,h.null⟩
  have name : m.lookup d.site.id = .ok (.loc d.site.loc) := h.ids.2.symm ▸ (h.names ok).1
  have ord : Object.Ordinary (finalCode g pos probe) := by cases probe <;> exact fun _ _ => rfl
  have free : History.Free m (finalCode g pos probe) := by cases probe <;> exact fun _ _ => rfl
  have run := runLines (γ := γ) (vs := []) spec valid ord ready name free (by omega)
  rw [h.ids.2] at run
  apply run w Φ
  intro exit out word
  unfold History.result
  iintro ⟨W,⟨%u,%budget,%rs,%facts,V⟩,F⟩
  obtain ⟨rfl,rfl,active,trace⟩ := facts
  obtain ⟨cap,len,le⟩ := observe trace
  obtain ⟨cost,change,limit⟩ := trace.cost
  have actual := change.added.size
  rw [List.length_map] at limit
  have current := h.advance change.shared change.added change.fresh change.expired active.vector active.plan
  rw [← cap,← len] at last
  simp only [Logic.resume]
  have finish := finalObservation (pos:=pos) (w:=w ++ events rs) calls ok current active.budget
    (by omega) fits last
  rw [change.shared] at finish
  unfold Views.loan at finish
  iapply finish $$ [$W $V $F]

theorem close (source : entry p g a lines pos probe) (ok : Valid g a)
    (valid : ∀ l ∈ lines, l.valid) (room : demand lines.length + extra probe ≤ 2^31)
    (fits : admitted probe) (calls : Caller.Spec p c) (spec : History.Spec p c.v c.pv borrow) :
    Complete p (result lines probe) := by
  intro γ Φ last
  unfold entry at source
  simp only [List.append_assoc] at source
  refine enterScript _ source calls ok ?_
  simp only [List.map_append,List.append_assoc,List.map_cons,List.cons_append,List.nil_append]
  intro d m h bound x y
  obtain ⟨ord,safe⟩ := regular g lines pos probe
  refine fill calls ok h x y (k:=.exec (save g) :: rest g lines pos probe) ord safe bound ?_
  intro q u word initial pair size
  obtain ⟨item,view,_⟩ := pair.first
  apply Saved.captureFirst calls ok initial view ord (by omega)
  intro mid saved growth
  unfold demand at room
  refine resume spec calls ok valid saved ?_ fits ?_
  · rw [pair.size]
    omega
  · rw [pair.size,pair.capacity]
    exact last

theorem verify (entry : History.Entry p g a lines pos) (ok : Valid g a)
    (valid : ∀ l ∈ lines, l.valid) (room : demand lines.length ≤ 2^31)
    (calls : Caller.Spec p c) (spec : History.Spec p c.v c.pv borrow) :
    VerifiedMain p (· = output lines) (fun _ => False) :=
  (close (probe:=none) entry ok valid room trivial calls spec).verified

end Theseus.Applications.Series
