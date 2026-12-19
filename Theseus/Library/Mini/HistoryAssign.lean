import Theseus.Library.Mini.HistoryPair
import Theseus.Library.Mini.HistoryScript

/-! Transfer the donor into the receiver using the imported xvalue
expression. Resume with the empty donor as the active vector. -/
namespace Theseus.Library.Mini.History
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Position where
  receiver : String
  op : String
  cast : String
  donor : String

def address (pos : Position) (id : String) :=
  Expr.unary ⟨.ptr ty,.prvalue,pos.op⟩ "&" false (target id pos.receiver)

def xvalue (pos : Position) (id : String) :=
  Expr.cast ⟨ty,.xvalue,pos.cast⟩ "NoOp" (target id pos.donor)

def transfer (pos : Position) (dst src : String) :=
  Stmt.eval (.call ⟨ty,.lvalue,pos.receiver⟩ assignName [address pos dst,xvalue pos src])

structure Shift (m out : Memory) (s t : Site) (q r : State) : Prop where
  effect : Reclaim m out (2*q.size+2) (Transfer.writes s t q) q.dynamic
  expired : Expired m out q.dynamic
  intact : ∀ j, r.dynamic j → out.blocks[j]? = m.blocks[j]?

variable {p : Program} {v : View} {pv : PlanView}
  {γ : GName} {m : Memory} {s t : Site} {q r : State} {b : Budget}
  {k : Code} {vs : Stack} {w : Word} {Φ : Post} {R : Assertion}

theorem switch (pos : Position) (assign : Transfer.Assignment p v pv)
    (pair : Pair v pv m s q t r b)
    (dst : m.lookup s.id = .ok (.loc s.loc)) (src : m.lookup t.id = .ok (.loc t.loc))
    (ordinary : Object.Ordinary k) (room : m.blocks.size+2*q.size+2 ≤ 2^31)
    (next : ∀ out, Shift m out s t q r →
      Pair v pv out t (State.empty r.plan) s r (counted b q.items) →
      heap γ out ∗ Transfer.owners v pv γ t (State.empty r.plan) s r (counted b q.items) ∗ R ⊢
        wp p (.live k vs out) (w ++ releases q.items) Φ) :
    heap γ m ∗ Transfer.owners v pv γ s q t r b ∗ R ⊢
      wp p (.live (.exec (transfer pos s.id t.id) :: k) vs m) w Φ := by
  have a : Eval p (address pos s.id) m (.ptr s.loc) m :=
    Object.addressOf (Eval.var dst) (v.address pair.active.vector)
  have d : Eval p (xvalue pos t.id) m (.loc t.loc) m :=
    Eval.cast (Eval.var src) (by decide) rfl
  have phase : Object.Ordinary (.drop :: k) := fun _ _ => ordinary _ _
  have run := (assign.assign (γ := γ) (vs := vs) pair.active.vector pair.other pair.active.plan
    pair.active.budget pair.same pair.apart phase room).unary (i := ⟨ty,.lvalue,pos.receiver⟩) a d
  have path : To p (.live (.exec (transfer pos s.id t.id) :: k) vs m)
      (.live (.eval (.call ⟨ty,.lvalue,pos.receiver⟩ assignName
        [address pos s.id,xvalue pos t.id]) :: .drop :: k) vs m) := Segment.one rfl rfl
  apply path.wp
  apply run w Φ
  intro exit out word
  unfold Transfer.assigned Transfer.owners Transfer.pair
  iintro ⟨H,⟨%facts,⟨V,T⟩,P⟩,F⟩
  obtain ⟨rfl,rfl,step,gone,keep,left,right,plan,apart⟩ := facts
  have live : Pair v pv out s r t (State.empty r.plan) (counted b q.items) :=
    ⟨⟨left,plan,counted_legal pair.active.budget _,step.dead _ pair.active.zero⟩,right,rfl,apart⟩
  have drop : To p (.live (.drop :: k) (.loc s.loc :: vs) out) (.live k vs out) :=
    Segment.one rfl rfl
  have finish := next out ⟨step,gone,keep⟩ live.reverse
  unfold Transfer.owners Transfer.pair at finish
  simp only [show (State.empty r.plan).plan = r.plan from rfl] at finish
  simp only [resume]
  iapply drop.wp finish $$ [$H $T $V $P $F]

end Theseus.Library.Mini.History
