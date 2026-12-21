import Theseus.Applications.CircularStart

/-! Results and exact allocation costs from the selected method
    contracts. A reference-returning call completes its loan before
    returning to expression evaluation. -/
noncomputable section
namespace Theseus.Applications.Circular
open Logic Logic.Indexed Iris Iris.BI Framework Framework.Borrowed Framework.Dialogue Library Library.Ring
open Library.Ring.Client (self query receiver read remove loadLoan)
local bi (IProp CppGF)

variable {p : Program} {V : View} {A : Attachment}
  {u o : String} {n : Nat} {xs : List Int} {x : Int}

theorem ask (api : Operations p V) (op : Query) (atCall : String) :
    Read p (focus V A u o n) xs (query atCall o op) (op.answer n xs.length) xs 1 := by
  intro γ m k vs ready phase room hist post R next
  dsimp only [focus] at ready next ⊢
  refine read api ready.live ready.name phase room xs op atCall hist post R ?_
  intro e out ev
  dsimp only [View.afterQuery]
  iintro ⟨H,⟨%facts,B⟩,R⟩
  obtain ⟨rfl,rfl,active,step⟩ := facts
  dsimp only [resume]
  iapply next out [] (ready.after active step) (step.widen (fun _ _ => trivial)) $$ [$H $B $R]

theorem takeFirst (api : Operations p V) (atCall : String) :
    Read p (focus V A u o n) (x :: xs) (Ring.Client.pop atCall o) (.num x) xs 12 := by
  intro γ m k vs ready phase room hist post R next
  dsimp only [focus] at ready next ⊢
  refine remove api ready.live ready.name phase room xs atCall hist post R ?_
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
  dsimp only [focus] at ready next ⊢
  let k' : Code := .cast ⟨.int,.prvalue,atCall⟩ "LValueToRValue" :: k
  let call : Expr := .call ⟨.int,.lvalue,atCall⟩ side.name [self atCall o false]
  have beginCall : To p (.live (.eval (endValue atCall o side) :: k) vs m)
      (.live (.eval call :: k') vs m) := Segment.one rfl rfl
  apply beginCall.wp
  have run := spec _ _ xs x γ m k' vs ready.live h (fun _ _ => phase _ _) room
  refine run.nullary (receiver ready.live ready.name atCall false) hist post R ?_
  intro e out ev
  iintro ⟨H,⟨%d,%facts,B⟩,R⟩
  obtain ⟨rfl,rfl,active,step,_⟩ := facts
  have after := next out (side.events m) (ready.after active step) (step.widen (fun _ _ => trivial))
  dsimp only [resume,k']
  iapply loadLoan (d := d) after atCall $$ [$H $B $R]

end Theseus.Applications.Circular
