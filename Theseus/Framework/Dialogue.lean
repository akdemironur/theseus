import Theseus.Framework.BorrowedEffects

/-! Methods with observable events. An interface gives the receiver's pure
    liveness, owned predicate and a changing frame of other caller obligations.
    Expressions may consume or produce logical elements, emit events and
    allocate temporary storage. Rules pass the entire resulting event history
    to the next operation, including across short-circuit tests. -/
noncomputable section
namespace Theseus.Framework.Dialogue
open Logic Logic.Indexed Iris Iris.BI Borrowed
local bi (IProp CppGF)

structure Protocol (α β : Type) where
  ready : Memory → Prop
  own : GName → α → Assertion
  context : β → Memory → Prop
  keep : GName → β → Assertion
  after : ∀ {r m out cost}, context r m → Changes m out cost (fun _ => True) → context r out

variable {α β : Type} {p : Program} {d : Protocol α β} {x y z : α} {r : β}
  {e f : Expr} {a b n : Nat} {answer : Int} {ss : List Stmt}

def Run (p : Program) (d : Protocol α β) (x : α) (r : β) (n : Nat)
    (ss : List Stmt) (answer : Int) : Prop :=
  ∀ γ m hist, d.ready m → d.context r m → m.blocks.size = n →
    iprop(heap γ m ∗ d.own γ x ∗ d.keep γ r ⊢ wp p (.live (code ss) [] m) hist (post answer))

def Read (p : Program) (d : Protocol α β) (x : α) (e : Expr)
    (v : Value) (y : α) (cost : Nat) : Prop :=
  ∀ γ m k vs, d.ready m → Object.Ordinary k → m.blocks.size + cost ≤ 2^31 →
    ∀ hist Φ (R : Assertion),
    (∀ out ev, d.ready out → Changes m out cost (fun _ => True) →
      iprop(heap γ out ∗ d.own γ y ∗ R ⊢ wp p (.live k (v :: vs) out) (hist ++ ev) Φ)) →
    iprop(heap γ m ∗ d.own γ x ∗ R ⊢ wp p (.live (.eval e :: k) vs m) hist Φ)

def Do (p : Program) (d : Protocol α β) (x : α) (s : Stmt) (y : α) (cost : Nat) : Prop :=
  ∀ γ m k vs, d.ready m → Object.Ordinary k → m.blocks.size + cost ≤ 2^31 →
    ∀ hist Φ (R : Assertion),
    (∀ out ev, d.ready out → Changes m out cost (fun _ => True) →
      iprop(heap γ out ∗ d.own γ y ∗ R ⊢ wp p (.live k vs out) (hist ++ ev) Φ)) →
    iprop(heap γ m ∗ d.own γ x ∗ R ⊢ wp p (.live (.exec s :: k) vs m) hist Φ)

theorem Run.next {s : Stmt} (head : Do p d x s y a)
    (room : n+a ≤ 2^31) (tail : Run p d y r (n+a) ss answer) :
    Run p d x r n (s :: ss) answer := by
  intro γ m hist ready ctx sz
  refine head γ m (code ss) [] ready (ordinary ss) (by omega) hist (post answer) _ ?_
  intro out ev active change
  exact tail γ out (hist ++ ev) active (d.after ctx change) (change.size.trans (by rw [sz]))

theorem Run.branch {failure : Stmt} (guard : Read p d x e (.num 0) y a)
    (room : n+a ≤ 2^31) (tail : Run p d y r (n+a) ss answer) :
    Run p d x r n (.branch e failure .skip :: ss) answer := by
  intro γ m hist ready ctx sz
  let k := Instr.choose e.info [.exec failure] [.exec .skip] :: code ss
  have start : To p (.live (code (.branch e failure .skip :: ss)) [] m)
      (.live (.eval e :: k) [] m) := Segment.one rfl rfl
  apply start.wp
  refine guard γ m k [] ready (fun _ _ => ordinary ss _ _) (by omega) hist (post answer) _ ?_
  intro out ev active change
  have skip : To p (.live k [.num 0] out) (.live (code ss) [] out) :=
    To.step (u := .live (.exec .skip :: code ss) [] out) rfl rfl (Segment.one rfl rfl)
  exact skip.wp (tail γ out (hist ++ ev) active (d.after ctx change) (change.size.trans (by rw [sz])))

end Theseus.Framework.Dialogue
