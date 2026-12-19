import Theseus.Applications.CircularStart

/-! Results and exact allocation costs from the selected method
    contracts. A reference-returning call completes its loan before
    returning to expression evaluation. -/
noncomputable section
namespace Theseus.Applications.Circular
open Logic Logic.Indexed Iris Iris.BI Framework Framework.Borrowed Framework.Dialogue Library Library.Ring
open Library.Ring.Client (self query receiver read remove loadLoan)
local bi (IProp CppGF)

variable {p : Program} {V : View} {A : Attachment} {I : IteratorView} {L : IteratorLifetime I}
  {u o t l q : String} {n j cost budget : Nat} {m out : Memory} {γ : GName}
  {xs ys : List Int} {x answer : Int} {ss : List Stmt} {W : Nat → Prop}

theorem ask (api : Operations p V) (op : Query) (atCall : String) :
    Read p (focus V A u o n) xs (query atCall o op) (op.answer n xs.length) xs 1 := by
  intro γ m k vs ready phase room hist post R next
  change Ready V A u o n m at ready
  have live := ready.live
  have name := ready.name
  dsimp only [focus] at next ⊢
  refine read api live name phase room xs op atCall hist post R ?_
  intro e out ev
  dsimp only [View.afterQuery]
  iintro ⟨H,⟨%facts,B⟩,R⟩
  obtain ⟨rfl,rfl,active,step⟩ := facts
  dsimp only [resume]
  iapply next out [] (ready.after active step) (step.widen (fun _ _ => trivial)) $$ [$H $B $R]

theorem takeFirst (api : Operations p V) (atCall : String) :
    Read p (focus V A u o n) (x :: xs) (Ring.Client.pop atCall o) (.num x) xs 12 := by
  intro γ m k vs ready phase room hist post R next
  change Ready V A u o n m at ready
  have live := ready.live
  have name := ready.name
  dsimp only [focus] at next ⊢
  refine remove api live name phase room xs atCall hist post R ?_
  intro e out ev
  dsimp only [View.afterPop]
  iintro ⟨H,⟨%facts,B⟩,R⟩
  obtain ⟨rfl,rfl,active,step⟩ := facts
  dsimp only [resume]
  iapply next out (Pop.events m) (ready.after active step) (step.widen (fun _ _ => trivial)) $$ [$H $B $R]

def endValue (atCall o : String) (side : End) : Expr :=
  .cast ⟨.int,.prvalue,atCall⟩ "LValueToRValue"
    (.call ⟨.int,.lvalue,atCall⟩ side.name [self atCall o false])

theorem inspectEnd (side : End) (spec : BorrowEnd p V side) (atCall : String)
    (h : xs[side.index xs.length]? = some x) :
    Read p (focus V A u o n) xs (endValue atCall o side) (.num x) xs side.cost := by
  intro γ m k vs ready phase room hist post R next
  change Ready V A u o n m at ready
  have live := ready.live
  have name := ready.name
  dsimp only [focus] at next ⊢
  let k' : Code := .cast ⟨.int,.prvalue,atCall⟩ "LValueToRValue" :: k
  let call : Expr := .call ⟨.int,.lvalue,atCall⟩ side.name [self atCall o false]
  have beginCall : To p (.live (.eval (endValue atCall o side) :: k) vs m)
      (.live (.eval call :: k') vs m) := Segment.one rfl rfl
  apply beginCall.wp
  have run := spec _ _ xs x γ m k' vs live h (fun _ _ => phase _ _) room
  refine run.nullary (receiver live name atCall false) hist post R ?_
  intro e out ev
  iintro ⟨H,⟨%d,%facts,B⟩,R⟩
  obtain ⟨rfl,rfl,active,step,_⟩ := facts
  have after := next out (side.events m) (ready.after active step) (step.widen (fun _ _ => trivial))
  dsimp only [resume,k']
  iapply loadLoan (d := d) after atCall $$ [$H $B $R]

end Theseus.Applications.Circular
