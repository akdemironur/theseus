import Theseus.Library.Ring.ClientEval
import Theseus.Library.Ring.LiteralPush

/-! Successful guards. In an inequality the method and the literal
may run in either order. In a logical disjunction the right operation
starts from the new sequence produced by the left. -/
noncomputable section
namespace Theseus.Library.Ring.Client
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {e f : Expr} {x : Int} {a b n : Nat}
  {xs ys zs : List Int}

theorem Evaluates.negate (run : Evaluates p V n xs ys e (.num 1) a) (i : Info) :
    Evaluates p V n xs ys (.unary i "!" false e) (.num 0) a := by
  intro γ m k vs live name phase room hist post R next
  let tail := Instr.unary i "!" false :: k
  have start : To p (.live (.eval (.unary i "!" false e) :: k) vs m)
      (.live (.eval e :: tail) vs m) := Segment.one rfl rfl
  apply start.wp
  refine run γ m tail vs live name (fun _ _ => phase _ _) room hist post R ?_
  intro out ev active step
  have negate : To p (.live tail (.num 1 :: vs) out) (.live k (.num 0 :: vs) out) :=
    Segment.one rfl rfl
  exact negate.wp (next out ev active step)

theorem Evaluates.disjoin (l : Evaluates p V n xs ys e (.num 0) a)
    (r : Evaluates p V n ys zs f (.num 0) b) (i : Info) :
    Evaluates p V n xs zs (.binary i "||" e f) (.num 0) (a+b) := by
  intro γ m k vs live name phase room hist post R next
  let tail := Instr.choose i [.push (.num 1)] [.eval f] :: k
  have start : To p (.live (.eval (.binary i "||" e f) :: k) vs m)
      (.live (.eval e :: tail) vs m) := Segment.one rfl rfl
  apply start.wp
  refine l γ m tail vs live name (fun _ _ => phase _ _) (by omega) hist post R ?_
  intro mid ev active step
  have take : To p (.live tail (.num 0 :: vs) mid) (.live (.eval f :: k) vs mid) :=
    Segment.one rfl rfl
  have name' : mid.lookup "d17" = .ok (.loc (fresh n).site.loc) := by
    simpa only [Memory.lookup,step.scopes] using name
  apply take.wp
  refine r γ mid k vs active name' phase (by rw [step.size]; omega) _ post R ?_
  intro out events active' step'
  rw [List.append_assoc]
  exact next out (ev ++ events) active' (step.trans step')

theorem Evaluates.unequal (l : Evaluates p V n xs ys e (.num x) a)
    (r : ∀ m, Eval p f m (.num x) m) (i : Info)
    (ordinary : binaryCode i "!=" e f = [.eval e,.eval f,.binary i "!=" false])
    (flat : callTree? (.binary i "!=" e f) = none)
    (scalar : Scalar.region? p i "!=" e f = none) :
    Evaluates p V n xs ys (.binary i "!=" e f) (.num 0) a := by
  intro γ m k vs live name phase room hist post R next
  have finish : ∀ (out : Memory) (rev : Bool),
      To p (.live (.binary i "!=" rev :: k) (.num x :: .num x :: vs) out)
        (.live k (.num 0 :: vs) out) := by
    intro out rev
    have ok : binaryOp out i.ty "!=" (.num x) (.num x) = .ok (out,.num 0) := by
      change Except.ok (out,boolean (x != x)) = _
      simp [boolean]
    refine Segment.one ?_ rfl
    change [applyBinary i "!=" rev k (.num x :: .num x :: vs) out] = _
    cases rev <;> simp [applyBinary,operands,ok]
  apply wp_next
  intro u h
  have noEvent : ∀ u, RollbackTrace.observe
      (.live (.eval (.binary i "!=" e f) :: k) vs m) u = [] := fun _ => rfl
  rw [noEvent,List.append_nil]
  cases h with
  | binary plan =>
    rw [← plan_iff.mp plan,ordinary]
    refine l γ m (.eval f :: .binary i "!=" false :: k) vs live name (fun _ _ => phase _ _) room _ post R ?_
    intro out ev active step
    apply (r out _ _).wp
    apply (finish out false).wp
    exact next out ev active step
  | rightFirst =>
    apply (r m _ _).wp
    refine l γ m (.binary i "!=" true :: k) _ live name (fun _ _ => phase _ _) room _ post R ?_
    intro out ev active step
    apply (finish out true).wp
    exact next out ev active step
  | interleave _ ht _ | nestedOrder _ ht _ _ _ => rw [flat] at ht; contradiction
  | scalarOrder _ reg _ =>
    have eq := Scalar.region_iff.mpr reg
    rw [scalar] at eq
    contradiction

theorem Evaluates.branch {m : Memory} {γ : GName} {tail : List Stmt} {R : Assertion}
    {hist : Logic.Word} {post : Post} (test : Evaluates p V n xs ys e (.num 0) a)
    (live : V.live (fresh n).site n m) (name : m.lookup "d17" = .ok (.loc (fresh n).site.loc))
    (room : m.blocks.size + a ≤ 2^31) (failure : Stmt)
    (next : ∀ out ev, V.live (fresh n).site n out → Changes m out a (fun _ => True) →
      iprop(heap γ out ∗ V.own (fresh n).site n γ ys ∗ R ⊢
        wp p (.live (rest tail) [] out) (hist ++ ev) post)) :
    heap γ m ∗ V.own (fresh n).site n γ xs ∗ R ⊢
      wp p (.live (rest (.branch e failure .skip :: tail)) [] m) hist post := by
  let k := Instr.choose e.info [.exec failure] [.exec .skip] :: rest tail
  have start : To p (.live (rest (.branch e failure .skip :: tail)) [] m)
      (.live (.eval e :: k) [] m) := Segment.one rfl rfl
  apply start.wp
  have phase : Object.Ordinary k := fun _ _ => ordinary tail _ _
  refine test γ m k [] live name phase room hist post R ?_
  intro out ev active step
  have skip : To p (.live k [.num 0] out) (.live (rest tail) [] out) :=
    To.step (u := .live (.exec .skip :: rest tail) [] out) rfl rfl (Segment.one rfl rfl)
  exact skip.wp (next out ev active step)

end Theseus.Library.Ring.Client
