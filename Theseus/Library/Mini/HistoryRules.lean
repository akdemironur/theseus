import Theseus.Library.Mini.HistoryExit
import Theseus.Library.Mini.HistoryTrace

/-! Sequential composition for checked histories of member expressions.
The capacity assumption is a bound on cumulative monotone machine slots,
independent of which legal answers and temporary identities arise. -/
namespace Theseus.Library.Mini.History
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {v : View} {pv : PlanView} {borrow : Append.SourceView}
  {γ : GName} {m : Memory} {s : Site} {q : State} {b : Budget} {a : Op}
  {k : Code} {vs : Stack} {e : Expr} {id : String} {es : List Call} {ops : List Op}
  {w : Word} {Φ : Post} {R : Assertion}

theorem command_rule (spec : Spec p v pv borrow) (ready : Ready v pv s m q b)
    (arg : Operand p borrow s m.enter q e a) (ordinary : Object.Ordinary k)
    (free : Free m k) (room : m.blocks.size+9*q.size+27 ≤ 2^31)
    (next : Continue p γ v pv s m q b a k vs w Φ R) :
    heap γ m ∗ usingPlan v pv γ s q b ∗ R ⊢
      wp p (.live (.exec (command id e) :: k) vs m) w Φ := by
  have path : To p (.live (.exec (command id e) :: k) vs m)
      (.live (.eval e :: tail id k vs) vs m.enter) :=
    Arguments.attempt.trans (Arguments.block.trans (Segment.one rfl rfl))
  have keep : heap γ m ⊢ heap γ m.enter := heap.transport (fun _ _ h => h) (v.runtime (m := m) ready.vector)
  have phase : Object.Ordinary (tail id k vs) := fun u z => ordinary u z
  have safe : ∀ j, escapesCleanup (Catch.object j) (tail id k vs) = false := by intro j;rfl
  have rule := call (γ := γ) (vs := vs) spec ready.enter arg phase safe
    (by change m.blocks.size+9*q.size+26 ≤ _;omega)
  apply path.wp
  iintro ⟨H,V,F⟩
  ihave H := keep $$ H
  iapply rule w Φ R (fun exit out word => by
    unfold post
    iintro ⟨H,⟨%u,%c,%sig,%facts,U,T⟩,F⟩
    obtain ⟨rfl,step,effect,live,plan⟩ := facts
    cases sig with
    | value val =>
      obtain ⟨d,effect,le⟩ := effect
      simp only [Signal.reply] at step
      simp only [Signal.exit,resume]
      iapply normal ready step effect le live plan next $$ [$H $U $F]
    | raised j code =>
      obtain ⟨d,effect,le,rfl⟩ := effect
      simp only [Signal.reply] at step
      simp only [Signal.exit,resume,Signal.rights]
      iapply rollback spec ready step effect le room live plan free next $$ [$H $U $T $F])
    $$ [$H $V $F]

theorem ordinary_code (ordinary : Object.Ordinary k) : Object.Ordinary (code es k) := by
  induction es with
  | nil => exact ordinary
  | cons _ _ ih => exact fun m val => ih m val

theorem free_code (free : Free m k) : Free m (code es k) := by
  induction es with
  | nil => exact free
  | cons _ _ ih => exact fun j hi => ih j hi

theorem sequence (spec : Spec p v pv borrow) (ready : Ready v pv s m q b)
    (legal : Admits p v pv borrow s m q b es ops) (ordinary : Object.Ordinary k)
    (free : Free m k) (room : m.blocks.size + slots q.size ops.length ≤ 2^31) :
    Rule γ p (.live (code es k) vs m) m (usingPlan v pv γ s q b)
      k vs (result v pv γ s m q b ops) := by
  induction legal with
  | @nil m q b =>
    intro w Φ R next
    have done := next .fall m []
    simp only [resume,List.append_nil,result] at done
    rw [show code [] k = k from rfl]
    iintro ⟨H,V,F⟩
    iapply done
    iframe H F
    iexists q
    iexists b
    iexists ([] : List Record)
    iframe
    ipureintro
    exact ⟨trivial,rfl,ready,.nil _ _ _⟩
  | @cons m q b a es ops e arg _ ih =>
    intro w Φ R next
    have bound := slots_head q.size ops.length
    rw [List.length_cons] at room
    refine command_rule (id := e.id) (k := code es k) spec ready arg
      (ordinary_code ordinary) (free_code free) (by omega) ?_
    intro mid u c answer d step effect le active
    have cost := slots_cons (count := ops.length) step.bound le
    have sz := effect.added.size
    have later : Free mid k := fun j ge => free j (by omega)
    refine ih step effect le active active later (by omega) (w ++ answer.events) Φ R ?_
    intro exit out word
    unfold result
    iintro ⟨H,⟨%v',%z,%rs,%facts,V⟩,F⟩
    obtain ⟨rfl,rfl,final,trace⟩ := facts
    have proceed := next .fall out (events (answer :: rs))
    simp only [resume,result,events,List.flatMap_cons,List.append_assoc] at proceed ⊢
    iapply proceed
    iframe H F
    iexists v'
    iexists z
    iexists (answer :: rs)
    iframe
    ipureintro
    exact ⟨trivial,rfl,final,.cons step effect le trace⟩

theorem block (spec : Spec p v pv borrow) (ready : Ready v pv s m q b)
    (legal : Admits p v pv borrow s m q b es ops) (ordinary : Object.Ordinary k)
    (free : Free m k) (room : m.blocks.size + slots q.size ops.length ≤ 2^31) :
    Rule γ p (.live (.exec (.seq (commands es)) :: k) vs m) m (usingPlan v pv γ s q b)
      k vs (result v pv γ s m q b ops) := by
  intro w Φ R next
  apply To.wp Arguments.seq
  exact sequence spec ready legal ordinary free room w Φ R next

end Theseus.Library.Mini.History
