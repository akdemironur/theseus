import Theseus.Library.Ring.Caller
import Theseus.Library.Ring.API

/-! Compositional expressions over the public view. A consumer may
retain any disjoint frame. Every call restores the view over its new
logical sequence, with the exact cost in spent allocation slots. -/
noncomputable section
namespace Theseus.Library.Ring.Client
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def Evaluates (p : Program) (V : View) (n : Nat) (xs ys : List Int)
    (e : Expr) (v : Value) (cost : Nat) : Prop :=
  ∀ γ m k vs, V.live (fresh n).site n m → m.lookup "d17" = .ok (.loc (fresh n).site.loc) →
    Object.Ordinary k → m.blocks.size + cost ≤ 2^31 →
    ∀ hist post (R : Assertion),
    (∀ out ev, V.live (fresh n).site n out → Changes m out cost (fun _ => True) →
      iprop(heap γ out ∗ V.own (fresh n).site n γ ys ∗ R ⊢
        wp p (.live k (v :: vs) out) (hist ++ ev) post)) →
    iprop(heap γ m ∗ V.own (fresh n).site n γ xs ∗ R ⊢
      wp p (.live (.eval e :: k) vs m) hist post)

variable {p : Program} {V : View} {n : Nat} {xs : List Int} {x : Int}

theorem ask (api : Operations p V) (op : Query) (atCall : String) :
    Evaluates p V n xs xs (query atCall "d17" op) (op.answer n xs.length) 1 := by
  intro γ m k vs live name phase room hist post R next
  refine read api live name phase room xs op atCall hist post R ?_
  intro e out ev
  dsimp only [View.afterQuery]
  iintro ⟨H,⟨%facts,B⟩,R⟩
  obtain ⟨rfl,rfl,active,step⟩ := facts
  dsimp only [resume]
  iapply next out [] active (step.widen (fun _ _ => trivial)) $$ [$H $B $R]

theorem takeFirst (api : Operations p V) (atCall : String) :
    Evaluates p V n (x :: xs) xs (pop atCall "d17") (.num x) 12 := by
  intro γ m k vs live name phase room hist post R next
  refine remove api live name phase room xs atCall hist post R ?_
  intro e out ev
  dsimp only [View.afterPop]
  iintro ⟨H,⟨%facts,B⟩,R⟩
  obtain ⟨rfl,rfl,active,step⟩ := facts
  dsimp only [resume]
  iapply next out (Pop.events m) active (step.widen (fun _ _ => trivial)) $$ [$H $B $R]

def endValue (atCall : String) (side : End) : Expr :=
  .cast ⟨.int,.prvalue,atCall⟩ "LValueToRValue"
    (.call ⟨.int,.lvalue,atCall⟩ side.name [self atCall "d17" false])

theorem loadLoan {γ : GName} {s : Site} {d : Addr} {out : Memory}
    {post : Post} {hist : Logic.Word} {k : Code} {vs : Stack} {R : Assertion}
    (next : heap γ out ∗ V.own s n γ xs ∗ R ⊢ wp p (.live k (.num x :: vs) out) hist post)
    (atCall : String) :
    heap γ out ∗ V.loan s n γ xs d x ∗ R ⊢
      wp p (.live (.cast ⟨.int,.prvalue,atCall⟩ "LValueToRValue" :: k) (.loc d :: vs) out)
        hist post := by
  unfold View.loan
  iintro ⟨H,⟨T,K⟩,R⟩
  ihave %fact := Indexed.agreement $$ [$H $T]
  obtain ⟨b,cell⟩ := fact
  have step : To p (.live (.cast ⟨.int,.prvalue,atCall⟩ "LValueToRValue" :: k)
      (.loc d :: vs) out) (.live k (.num x :: vs) out) := by
    refine Segment.one ?_ rfl
    let i : Info := ⟨.int,.prvalue,atCall⟩
    change [applyCast i "LValueToRValue" k (.loc d :: vs) out] = _
    have ok := cell.load (by intro bad; cases bad)
    simp [applyCast,Theseus.pop,i,castValue,ok,Bind.bind,Except.bind,checked]
    rfl
  ihave B := K $$ T
  iapply step.wp next $$ [$H $B $R]

theorem inspectEnd (side : End) (spec : BorrowEnd p V side) (atCall : String)
    (h : xs[side.index xs.length]? = some x) :
    Evaluates p V n xs xs (endValue atCall side) (.num x) side.cost := by
  intro γ m k vs live name phase room hist post R next
  let k' : Code := .cast ⟨.int,.prvalue,atCall⟩ "LValueToRValue" :: k
  let call : Expr := .call ⟨.int,.lvalue,atCall⟩ side.name [self atCall "d17" false]
  have beginCall : To p (.live (.eval (endValue atCall side) :: k) vs m)
      (.live (.eval call :: k') vs m) := Segment.one rfl rfl
  apply beginCall.wp
  have run := spec _ _ xs x γ m k' vs live h (fun _ _ => phase _ _) room
  refine run.nullary (receiver live name atCall false) hist post R ?_
  intro e out ev
  iintro ⟨H,⟨%d,%facts,B⟩,R⟩
  obtain ⟨rfl,rfl,active,step,_⟩ := facts
  have after := next out (side.events m) active (step.widen (fun _ _ => trivial))
  dsimp only [resume,k']
  iapply loadLoan (d := d) after atCall $$ [$H $B $R]

end Theseus.Library.Ring.Client
