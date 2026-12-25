import Theseus.Framework.Progress
import Theseus.Logic.OrdinaryGuard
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

alias andSkip := OrdinaryEval.andSkip
alias andThen := OrdinaryEval.andThen
alias compareBoth := OrdinaryEval.compareBoth
alias unequal := OrdinaryEval.unequal

theorem inBlock (run : OrdinaryEval p e m.enter v out.enter) :
    CheckedExec p (.block [.eval e]) m out := by
  intro k vs phase
  refine Arguments.block.trans ?_
  exact (run.discard (k:=.leave :: k) phase).trans (Arguments.leave rfl)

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
