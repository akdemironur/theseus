import Theseus.Framework.Progress
import Theseus.Logic.OrdinaryEval
import Theseus.Logic.ReturnRules

/-! A loop whose condition can change memory. The continuation is arbitrary
but must be ordinary for the selected operations. A successful step proves
the remaining cost exactly, including temporary slots used by the guard.
The variant is independent of that cost. -/
namespace Theseus.Framework
open Logic Logic.Indexed

def CheckedExec (p : Program) (s : Stmt) (m out : Memory) : Prop :=
  ∀ k vs, Object.Ordinary k →
    To p (.live (.exec s :: k) vs m) (.live k vs out)

namespace Guard

variable {p : Program} {e rhs : Expr} {i : Info} {m mid out : Memory} {v : Value} {hit : Bool}

theorem andSkip (left : OrdinaryEval p e m (boolean false) mid) :
    OrdinaryEval p (.binary i "&&" e rhs) m (boolean false) mid := by
  intro k vs phase
  let branch := Instr.choose i [.eval rhs] [.push (.num 0)]
  refine To.step (u := .live (.eval e :: branch :: k) vs m) rfl rfl ?_
  refine (left (branch :: k) vs phase).trans ?_
  exact (To.choose (b := false) rfl).trans (Segment.one rfl rfl)

theorem andThen (left : OrdinaryEval p e m (boolean true) mid)
    (right : OrdinaryEval p rhs mid (boolean hit) out) :
    OrdinaryEval p (.binary i "&&" e rhs) m (boolean hit) out := by
  intro k vs phase
  let branch := Instr.choose i [.eval rhs] [.push (.num 0)]
  refine To.step (u := .live (.eval e :: branch :: k) vs m) rfl rfl ?_
  refine (left (branch :: k) vs phase).trans ((To.choose (b := true) rfl).trans ?_)
  exact right _ _ phase

theorem inBlock (run : OrdinaryEval p e m.enter v out.enter) :
    CheckedExec p (.block [.eval e]) m out := by
  intro k vs phase
  refine Arguments.block.trans ?_
  exact (run.discard (k:=.leave :: k) phase).trans (Arguments.leave rfl)

open CoreLife in
/-- Evaluate a comparison in both operand orders. The key is stable
    before and after the left operand. A scalar evaluation would require
    a form for both operands, so either one can rule it out. -/
theorem compareBoth {l r : Expr} {info : Info} {x y : Int} {op : String} {result : Value}
    (first : OrdinaryEval p l m (.num x) out) (key : Eval p r m (.num y) m)
    (later : Eval p r out (.num y) out)
    (plan : callTree? l = none) (plain : binaryCode info op l r = ordinaryCode info op l r)
    (compute : binaryOp out info.ty op (.num x) (.num y) = .ok (out,result))
    (flat : ∀ t, ¬Theseus.Scalar.Form p (.binary info op l r) t) :
    OrdinaryEval p (.binary info op l r) m result out := by
  intro k vs phase
  have missing : callTree? (.binary info op l r) = none := by
    cases ok : reversible op <;> simp [callTree?,plan,ok]
  apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
  intro u hu
  cases hu with
  | binary choice =>
    have ordinary : binaryCode info op l r = [.eval l,.eval r,.binary info op false] := by
      rw [plain]
      simp [ordinaryCode,missing]
    rw [← plan_iff.mp choice,ordinary]
    refine (first (.eval r :: .binary info op false :: k) vs phase).trans
      ((later _ _).trans (Segment.one ?_ rfl))
    change [applyBinary info op false k (.num y :: .num x :: vs) out] = _
    simp [applyBinary,operands,compute]
  | rightFirst =>
    refine (key _ _).trans ((first (.binary info op true :: k) (.num y :: vs) phase).trans
      (Segment.one ?_ rfl))
    change [applyBinary info op true k (.num x :: .num y :: vs) out] = _
    simp [applyBinary,operands,compute]
  | interleave _ ht _ | nestedOrder _ ht _ _ _ => rw [missing] at ht; contradiction
  | scalarOrder _ reg _ =>
    exact (flat _ reg.2.1).elim

theorem unequal {l r : Expr} {info : Info} {x y : Int} (first : OrdinaryEval p l m (.num x) out) (key : Eval p r m (.num y) m)
    (later : Eval p r out (.num y) out)
    (plan : callTree? l = none) (flat : ∀ term, ¬Theseus.Scalar.Form p r term) :
    OrdinaryEval p (.binary info "!=" l r) m (boolean (x != y)) out := by
  refine compareBoth first key later plan rfl rfl ?_
  intro _ form
  cases form with
  | binary _ _ _ right => exact flat _ right

end Guard

namespace While

variable {α β : Type} {p : Program} {test : Expr} {body : Stmt}
  {k : Code} {vs : Stack} {m : Memory} {x : α}

/-- The guard may stop even when the rank is positive. `checked` describes
the post-guard state, indexed by both the entry state and the guard value.
The cost counts cumulative slots through the last guard, including holes. -/
theorem account (inv : α → Memory → Prop) (rank cost : α → Nat) (result : α → β)
    (checked : α → Memory → Bool → Memory → Prop) (done : β → Memory → Prop)
    (phase : Object.Ordinary k) (start : inv x m)
    (guard : ∀ a u, inv a u → ∃ b v, checked a u b v ∧ OrdinaryEval p test u (boolean b) v)
    (advance : ∀ a u v, inv a u → checked a u true v →
      ∃ b w, CheckedExec p body v w ∧ inv b w ∧ rank b < rank a ∧
        result b = result a ∧ w.blocks.size + cost b = u.blocks.size + cost a)
    (exit : ∀ a u v, inv a u → checked a u false v →
      done (result a) v ∧ v.blocks.size = u.blocks.size + cost a) :
    ∃ out, done (result x) out ∧ out.blocks.size = m.blocks.size + cost x ∧
      To p (.live (loopTest test body .skip ++ k) vs m) (.live k vs out) := by
  generalize index : rank x = n
  induction n using Nat.strongRecOn generalizing x m with
  | ind n ih =>
    obtain ⟨b,v,after,evaluated⟩ := guard x m start
    let branch := Instr.choose test.info (loopBody test body .skip) []
    have path := evaluated (branch :: k) vs phase
    cases b
    · obtain ⟨finished,spent⟩ := exit x m v start after
      exact ⟨v,finished,spent,path.trans (To.choose (b:=false) rfl)⟩
    obtain ⟨y,w,step,inv',less,eq,spent⟩ := advance x m v start after
    obtain ⟨out,finished,remaining,tail⟩ := ih (rank y) (by omega) inv' rfl
    refine ⟨out,eq ▸ finished,remaining.trans spent,?_⟩
    refine path.trans ((To.choose (b:=true) rfl).trans ?_)
    refine (step (.again test body .skip :: k) vs phase).trans ?_
    refine To.step (u:=.live (.exec .skip :: loopTest test body .skip ++ k) vs w) rfl rfl ?_
    exact (Exec.skip _ _).trans tail

end While
end Theseus.Framework
