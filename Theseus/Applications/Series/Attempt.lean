import Theseus.Framework.Caught
import Theseus.Library.Mini.HistoryEntry
import Theseus.Library.Mini.HistoryExit
import Theseus.Library.Mini.HistoryTrace
import Theseus.Library.Reverse.ClientArray

/-! The public single-operation law supplies either the method result or
the exception and its permissions. Restore the outer scope in both cases.
The next step is quantified over every legal transition. -/
namespace Theseus.Applications.Series
open Library Mini Mini.History Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {v : Mini.View} {pv : PlanView} {borrow : Append.SourceView}
  {s : Site} {m : Memory} {q : Mini.State} {b : Budget} {γ : GName} {line : Line}
  {k : Code} {vs : Stack} {w : Word} {Φ : Post} {R : Assertion}

theorem receiver (live : v.live s q m) (name : m.lookup s.id = .ok (.loc s.loc))
    (valid : line.valid) :
    Operand p borrow s m q (line.call s.id).expr line.op := by
  have variableAt : Eval p (target s.id line.pos) m (.loc s.loc) m := Eval.var name
  have lhs : Eval p (direct s.id line.pos) m (.ptr s.loc) m :=
    Object.addressOf variableAt (v.address live)
  have rhs : Eval p (reader s.id line.pos) m (.ptr s.loc) m :=
    Mini.View.receiver (v := v) live variableAt
  rcases line with ⟨id,pos,action⟩
  cases action with
  | size => exact .size rhs
  | capacity => exact .capacity rhs
  | clear => exact .clear lhs
  | reserve move n loc =>
    have lit : Eval p (.lit ⟨.int,.prvalue,loc⟩ n) m (.num n) m := by
      rw [← Automatic.Site.literal_int loc (show Fits n from valid)]
      exact Eval.lit
    cases move
    · exact .reserve lhs lit valid
    · exact .move lhs lit valid


theorem operate (spec : History.Spec p v pv borrow)
    (ready : Ready v pv s m q b) (name : m.lookup s.id = .ok (.loc s.loc))
    (valid : line.valid) (ordinary : Object.Ordinary k) (free : History.Free m k)
    (room : m.blocks.size + 9*q.size + 27 ≤ 2^31)
    (next : Continue p γ v pv s m q b line.op k vs w Φ R) :
    heap γ m ∗ usingPlan v pv γ s q b ∗ R ⊢ wp p
      (.live (.exec (command line.id (line.call s.id).expr) :: k) vs m) w Φ := by
  have phase : Object.Ordinary (tail line.id k vs) := fun x z => ordinary x z
  have call := History.call (γ := γ) (vs := vs) spec ready.enter
    (receiver (v := v) ready.enter.vector name valid) phase (fun _ => rfl)
    (by change m.blocks.size + 9*q.size + 26 ≤ _; omega)
  refine Framework.attempted (Catch.arm line.id []) (v.runtime ready.vector) call ?_
  intro exit out word
  unfold History.post
  iintro ⟨H,⟨%u,%c,%sig,%facts,U,T⟩,F⟩
  obtain ⟨rfl,step,effect,live,plan⟩ := facts
  cases sig with
  | value val =>
    obtain ⟨d,effect,le⟩ := effect
    simp only [Signal.reply] at step
    simp only [Signal.exit,resume]
    have exitProof := History.normal (id := line.id) ready step effect le live plan next
    unfold History.tail at exitProof
    iapply exitProof $$ [$H $U $F]
  | raised j code =>
    obtain ⟨d,effect,le,rfl⟩ := effect
    simp only [Signal.reply] at step
    simp only [Signal.exit,resume,Signal.rights]
    have exitProof := History.rollback (id := line.id) spec ready step effect le room live plan free next
    unfold History.tail at exitProof
    iapply exitProof $$ [$H $U $T $F]

end Theseus.Applications.Series
