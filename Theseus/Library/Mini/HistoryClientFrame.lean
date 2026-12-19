import Theseus.Library.Mini.HighWater
import Theseus.Library.Mini.HistoryPair
import Theseus.Library.Mini.ClientRules

/-! Keep both original source objects and the saved pointer slot
through an arbitrary history. The pointer may become stale. The
capacity expression never reads that slot. -/
noncomputable section
namespace Theseus.Library.Mini.History
open Logic Logic.Indexed Iris Iris.BI Caller
local bi (IProp CppGF)

def answer (g : File) (pos : String) := Stmt.ret (some (getter g.vector capacityName pos))

def main (g : File) (a : Input) (lines : List Line) (pos : String) :=
  prologue g a ++ pushes g ++ [save g] ++ commands (lines.map (Line.call g.vector)) ++ [answer g pos]

def Entry (p : Program) (g : File) (a : Input) (lines : List Line) (pos : String) :=
  initial p = .live [.exec (.block (main g a lines pos)),.endCall "main" .int] [] {}

def returns (g : File) (pos : String) := [Instr.exec (answer g pos),.leave,.endCall "main" .int]

def suffix (g : File) (lines : List Line) (pos : String) :=
  code (lines.map (Line.call g.vector)) (returns g pos)

theorem safe (g : File) (lines : List Line) (pos : String) (m : Memory) :
    Object.Ordinary (suffix g lines pos) ∧ Safe (suffix g lines pos) ∧ Free m (suffix g lines pos) := by
  unfold suffix code
  generalize commands _ = ss
  induction ss with
  | nil => exact ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  | cons _ _ ih => exact ⟨ih.1,ih.2.1,ih.2.2⟩

variable {p : Program} {c : Views} {g : File} {a : Input} {d : Owners} {q : State}
  {m : Memory} {γ : GName} {b : Budget} {ptr : Saved} {w : Word} {Φ : Post}
  {pos : String} {R : Assertion} {lines : List Line} {borrow : Append.SourceView}

def afterFill (g : File) (lines : List Line) (pos : String) :=
  Instr.exec (save g) :: suffix g lines pos

theorem enter (calls : Caller.Spec p c) (entry : Entry p g a lines pos) (ok : Valid g a)
    (next : starts p c γ g a ((pushes g).map Instr.exec ++ afterFill g lines pos) Φ) :
    initialWorld γ (initial p) ⊢ wp p (initial p) [] Φ := by
  unfold Entry main at entry
  simp only [List.append_assoc] at entry
  refine enterScript _ entry calls ok ?_
  simp only [List.map_append,List.append_assoc,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append]
  exact next

theorem returnCapacity (spec : Caller.Spec p c) (ok : Valid g a)
    (h : Frame c g d (some ptr) q m) (room : m.blocks.size + 1 ≤ 2^31)
    (next : ∀ out, Frame c g d (some ptr) q out → out.blocks.size = m.blocks.size+1 →
      heap γ out ∗ c.loan γ d q b ∗ R ⊢
        wp p (.live (.leave :: ending) [.num q.cap] out) w Φ) :
    heap γ m ∗ c.loan γ d q b ∗ R ⊢ wp p (.live (returns g pos) [] m) w Φ := by
  refine To.wp (t := .live (.eval (getter g.vector capacityName pos) :: returning) [] m)
    (Segment.one rfl rfl) ?_
  apply Observation.capacity (k := returning) spec (h.names ok).1 (.refl _ _) h.valid h.plan
    (fun _ _ => rfl) room
  intro out live _ step
  exact To.wp (Segment.one rfl rfl) (next _ (h.observed step live) step.size)

theorem history (spec : Spec p c.v c.pv borrow)
    (ok : Valid g a) (valid : ∀ l ∈ lines, l.valid)
    (h : Frame c g d (some ptr) q m) (room : m.blocks.size + slots q.size lines.length ≤ 2^31)
    (next : ∀ out u b rs, Frame c g d (some ptr) u out → u.plan = q.plan → b.Legal →
      Trace d.site m q (unlimited 1) (lines.map Line.op) out u b rs →
      heap γ out ∗ c.loan γ d u b ∗ R ⊢ wp p (.live (returns g pos) [] out) (w ++ events rs) Φ) :
    heap γ m ∗ c.loan γ d q (unlimited 1) ∗ R ⊢ wp p (.live (suffix g lines pos) [] m) w Φ := by
  have ready : Ready c.v c.pv d.site m q (unlimited 1) :=
    ⟨h.valid,h.plan,by unfold Budget.Legal unlimited Fits;decide,h.null⟩
  have name : m.lookup d.site.id = .ok (.loc d.site.loc) := h.ids.2.symm ▸ (h.names ok).1
  have admitted := script (v := c.v) (p := p) (pv := c.pv) (borrow := borrow)
    (b := unlimited 1) h.valid name valid
  rw [h.ids.2] at admitted
  apply sequence spec ready admitted (k := returns g pos) (fun _ _ => rfl) (fun _ _ => rfl)
    (by simpa only [List.length_map] using room) w Φ
  intro exit out word
  unfold result
  iintro ⟨W,⟨%u,%b,%rs,%facts,V⟩,F⟩
  obtain ⟨rfl,rfl,active,trace⟩ := facts
  have effect := trace.cost.choose_spec.1
  have after := h.advance effect.shared effect.added effect.fresh effect.expired active.vector active.plan
  simp only [resume]
  unfold Views.loan at next
  iapply next out u b rs after effect.shared active.budget trace $$ [$W $V $F]

end Theseus.Library.Mini.History
