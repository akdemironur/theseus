import ReplacementClient

/-! From the public initial-state equation through the five machine cuts
    to the exact caught return. No implementation is available here. -/
noncomputable section
namespace Theseus.Tests.Replacement
open Logic Library Library.Unique Framework.Automatic Applications.Owning Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {γ : GName} {Q : Logic.Post}
  {x y z r : Int} {m : Memory}

def script (x y z : Int) := before x y ++ (changeOwner ++ (handOff ++ (again z ++ releaseLast)))
def report (x y z : Int) (m : Memory) :=
  (∃ first, Live first 5 x ∧ Live first 15 y) ∧
  (∃ assigned, Committed y assigned) ∧ (∃ adopted, Committed y adopted) ∧
  (∃ third, Live third 15 y ∧ Live third 31 z) ∧ Prepared y m

theorem movements (spec : Spec p V) (fx : Fits x) (fy : Fits y) (fz : Fits z) :
    Span (interface V) p [] 1 (script x y z) (owners y none) 36 (report x y z) :=
  Span.join (prepare spec fx fy) (Span.join (replace spec)
    (Span.join (readopt spec) (Span.join (acquire spec fz) (clear spec))))

def word := entry c ++ entry b ++ entry a
def value := Caller.read (f.atPos 16 11) (f.atPos 16 12) f.c
def site := Caller.info .void (f.atPos 16 5)
def resumeCatch := handler f.answer (f.atPos 18 12)
def last := Instr.exec (.eval (.raise site (some value))) :: .leave :: resumeCatch

/-- Reconcile the ledger value with the physical observation at the
    checkpoint before permitting the throw and the catch to proceed. -/
theorem throwRead (spec : Spec p V) (current : Frame (interface V) (owners r none) [{},{}] 36 m)
    (checkpoint : Prepared y m) (finish : ReturnAt p γ y word 42 Q) :
    Indexed.heap γ m ∗ (interface V).resources γ (owners r none) ⊢ wp p (.live last [] m) [] Q := by
  have read : Expression (interface V) p (owners r none) 36 value (.num r) (owners r none) 1 := by
    cpp_automatic_run
  let k := Instr.throwValue site .int :: .drop :: .leave :: resumeCatch
  have go : To p (.live last [] m) (.live (.eval value :: k) [] m) :=
    To.step rfl rfl (Segment.one rfl rfl)
  apply go.wp
  iintro H
  ihave %active := readAt (s := c) (j := 15) (x := r) current (by cpp_edit_slot) $$ H
  have eq : r = y := by
    have same := active.2.symm.trans checkpoint.1.2.2
    cases same
    rfl
  subst r
  iapply (read γ k [] current (fun _ _ => rfl)).use (fun exit out w => by
    dsimp only [result,interface]
    iintro ⟨W,%facts,A⟩
    obtain ⟨rfl,rfl,after⟩ := facts
    simp only [resume,List.append_nil,k,resumeCatch]
    iapply recover (i := site) (id := f.answer) (pos := f.atPos 18 12) (x := y)
      spec.destroy after finish (by change 42 ≤ 2^31; decide) $$ [$W $A]) $$ H

def Checked (p : Program) (x y z : Int) :=
  ∀ γ Q, (∀ mid, report x y z mid → ReturnAt p γ y word 42 Q) →
    iprop(initialWorld γ (initial p) ⊢ wp p (initial p) [] Q)

theorem client (spec : Spec p V) (entry : Caller.EntryB p f x y z)
    (fx : Fits x) (fy : Fits y) (fz : Fits z) : Checked p x y z := by
  intro γ Q final
  unfold Caller.EntryB Caller.Entry at entry
  rw [entry]
  apply To.wp Arguments.block
  apply To.wp Arguments.attempt
  apply To.wp Arguments.block
  let init : Memory := ⟨#[none],[{},{},{}]⟩
  have frame : Frame (interface V) [] [{},{}] 1 init := Frame.start (interface V) rfl
  have beginHeap : Indexed.heap γ {} ⊢ Indexed.heap γ init :=
    Indexed.heap.transport (fun _ _ h => h) rfl
  have phases := movements spec fx fy fz γ last frame (fun _ _ => rfl)
  change iprop(world γ {} ⊢ wp p (.live ((script x y z).map Instr.exec ++ last) [] init) [] Q)
  refine (Indexed.of_scalar.trans beginHeap).trans ?_
  iintro W
  iapply phases.use (fun exit mid w => by
    iintro ⟨W,⟨%facts,H⟩⟩
    obtain ⟨rfl,rfl,current,stages⟩ := facts
    simp only [resume,List.nil_append]
    iapply throwRead spec current stages.2.2.2.2 (final mid stages) $$ [$W $H])
  rw [Ledger.unit]
  iframe

theorem Checked.receipt (proof : Checked p x y z) : Receipt p y word 42 :=
  fun γ Q finish => proof γ Q (fun _ _ => finish)

theorem Checked.observation {w : Word} {o : Outcome} (proof : Checked p x y z)
    (path : RollbackTrace.Walk p .all (initial p) w (.final o)) :
    o = .normal y ∧ w = word ∧ ∃ mid, report x y z mid := by
  refine closed_post (Φ := fun v actual =>
    iprop(⌜actual = .normal y ∧ v = word ∧ ∃ mid, report x y z mid⌝)) ?_ path BIBase.Entails.rfl
  intro γ
  apply proof
  intro m bound out sc _ _
  apply (Arguments.mainReturn (by simp [Memory.actions,Memory.interleaveExits,sc])).wp
  apply wp_end
  iintro _
  ipureintro
  exact ⟨rfl,rfl,m,bound⟩

#print axioms movements
#print axioms throwRead
#print axioms client
#print axioms Checked.receipt
#print axioms Checked.observation
end Theseus.Tests.Replacement
