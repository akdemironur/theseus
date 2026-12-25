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

/-! Lift effectful expressions through !, short-circuit || and checks
    against pure scalar expressions. Inequality checks require both
    evaluation orders and evidence excluding other decompositions. -/

open Logic Logic.Indexed
variable {α β : Type} {p : Program} {d : Protocol α β} {x y z : α}
  {e f : Expr} {a b : Nat} {v : Int}

theorem Read.negate (run : Read p d x e (.num 1) y a) {i : Info} :
    Read p d x (.unary i "!" false e) (.num 0) y a := by
  intro γ m k vs live phase room hist post R next
  let tail := Instr.unary i "!" false :: k
  have start : To p (.live (.eval (.unary i "!" false e) :: k) vs m)
      (.live (.eval e :: tail) vs m) := Segment.one rfl rfl
  apply start.wp
  refine run γ m tail vs live (fun _ _ => phase _ _) room hist post R ?_
  intro out ev active step
  have negate : To p (.live tail (.num 1 :: vs) out) (.live k (.num 0 :: vs) out) :=
    Segment.one rfl rfl
  exact negate.wp (next out ev active step)

theorem Read.disjoin (l : Read p d x e (.num 0) y a)
    (r : Read p d y f (.num 0) z b) {i : Info} :
    Read p d x (.binary i "||" e f) (.num 0) z (a+b) := by
  intro γ m k vs live phase room hist post R next
  let tail := Instr.choose i [.push (.num 1)] [.eval f] :: k
  have start : To p (.live (.eval (.binary i "||" e f) :: k) vs m)
      (.live (.eval e :: tail) vs m) := Segment.one rfl rfl
  apply start.wp
  refine l γ m tail vs live (fun _ _ => phase _ _) (by omega) hist post R ?_
  intro mid ev active step
  have take : To p (.live tail (.num 0 :: vs) mid) (.live (.eval f :: k) vs mid) :=
    Segment.one rfl rfl
  apply take.wp
  refine r γ mid k vs active phase (by rw [step.size]; omega) _ post R ?_
  intro out events active' step'
  rw [List.append_assoc]
  exact next out (ev ++ events) active' (step.trans step')

theorem Read.unequal (l : Read p d x e (.num v) y a)
    (r : ∀ m, Eval p f m (.num v) m) {i : Info}
    (ordinary : binaryCode i "!=" e f = [.eval e,.eval f,.binary i "!=" false])
    (flat : callTree? (.binary i "!=" e f) = none)
    (scalar : Scalar.region? p i "!=" e f = none) :
    Read p d x (.binary i "!=" e f) (.num 0) y a := by
  intro γ m k vs live phase room hist post R next
  have finish : ∀ (out : Memory) (rev : Bool),
      To p (.live (.binary i "!=" rev :: k) (.num v :: .num v :: vs) out)
        (.live k (.num 0 :: vs) out) := by
    intro out rev
    have ok : binaryOp out i.ty "!=" (.num v) (.num v) = .ok (out,.num 0) := by
      change Except.ok (out,boolean (v != v)) = _
      simp [boolean]
    refine Segment.one ?_ rfl
    change [applyBinary i "!=" rev k (.num v :: .num v :: vs) out] = _
    cases rev <;> simp [applyBinary,operands,ok]
  apply wp_next
  intro u h
  have noEvent : ∀ u, RollbackTrace.observe
      (.live (.eval (.binary i "!=" e f) :: k) vs m) u = [] := fun _ => rfl
  rw [noEvent,List.append_nil]
  cases h with
  | binary plan =>
    rw [← plan_iff.mp plan,ordinary]
    refine l γ m (.eval f :: .binary i "!=" false :: k) vs live (fun _ _ => phase _ _) room _ post R ?_
    intro out ev active step
    apply (r out _ _).wp
    apply (finish out false).wp
    exact next out ev active step
  | rightFirst =>
    apply (r m _ _).wp
    refine l γ m (.binary i "!=" true :: k) _ live (fun _ _ => phase _ _) room _ post R ?_
    intro out ev active step
    apply (finish out true).wp
    exact next out ev active step
  | interleave _ ht _ | nestedOrder _ ht _ _ _ => rw [flat] at ht; contradiction
  | scalarOrder _ reg _ =>
    have eq := Scalar.region_iff.mpr reg
    rw [scalar] at eq
    contradiction

end Theseus.Framework.Dialogue
