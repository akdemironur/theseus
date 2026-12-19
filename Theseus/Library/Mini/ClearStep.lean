import Theseus.Library.Mini.Pop
import Theseus.Logic.ManyRules

/-! Pop is invoked with the current receiver from a new iteration scope.
Dispatch must be valid also for calls made during the vector destructor. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

theorem State.fromLast {motive : State → Prop}
    (empty : ∀ r j c, motive ⟨r,j,[],c⟩)
    (push : ∀ q x, motive q → motive (q.push x)) : ∀ q, motive q := by
  rintro ⟨r,j,xs,c⟩
  have go : ∀ ys : List Item, motive ⟨r,j,ys.reverse,c⟩ := by
    intro ys
    induction ys with
    | nil => exact empty _ _ _
    | cons x ys ih =>
      rw [List.reverse_cons]
      exact push _ x ih
  simpa using go xs.reverse

def Dispatch (s : Site) (phase : Phase) (k : Code) : Prop :=
  ∀ {m}, Method.Direct m s.loc (s.header phase) cls →
    dispatchPhase m (.loc s.loc) k = .loc s.loc

theorem Dispatch.ordinary {s : Site} {phase : Phase} {k : Code}
    (h : Object.Ordinary k) : Dispatch s phase k := fun _ => h _ _

namespace Clear

abbrev test := loopTest Source.nonempty Source.iteration .skip
abbrev again := Instr.again Source.nonempty Source.iteration .skip

variable {p : Program} {m : Memory} {s : Site} {q : State} {x : Item} {b : Budget}
  {phase : Phase} {k : Code} {vs : Stack}

theorem guard (h : Ready m s q phase) (ctx : Context m s q) :
    Eval p Source.nonempty m (boolean ((q.size : Int) > 0)) m := by
  have zero : Eval p (.lit (Source.info "155:16") 0) m (.num 0) m := Eval.lit
  exact Eval.binary ((ctx.inside h.vector).loadCount _) zero rfl rfl rfl rfl

theorem iteration (link : Header.Linked library p) (h : Ready m s (q.push x) phase)
    (ctx : Context m s (q.push x)) (plan : PlanAt m q.plan b) (legal : b.Legal)
    (ok : phase = .live ∨ phase = .destroying) (dispatch : Dispatch s phase k)
    (room : m.blocks.size + 2 ≤ 2^31) :
    ∃ out, Segment p (.live (.exec Source.iteration :: again :: k) vs m)
        (.live (test ++ k) vs out) [x.entry] ∧
      Reclaim m out 2 ((q.push x).touches s) x.owns ∧
      Ready out s q phase ∧ PlanAt out q.plan b.record := by
  let rest := Instr.drop :: .leave :: again :: k
  let i := Source.info "155:19" .void
  have recv : Eval p (Source.addr "155:19" ty (Source.self "155:19")) m.enter (.ptr s.loc) m.enter :=
    Object.addressOf ((ctx.enter.inside h.enter.vector).self _) h.enter.layout.vector.direct.address
  have start : To p (.live (.exec Source.iteration :: again :: k) vs m)
      (.live (.invoke i popName [0] :: rest) (.ptr s.loc :: vs) m.enter) := by
    refine Arguments.block.trans ?_
    refine To.step (u := .live (.eval Source.popCall :: rest) vs m.enter) rfl rfl ?_
    exact Arguments.call1.trans (recv _ _)
  obtain ⟨out,run,change,after,charged⟩ := pop (i := i) (order := [0]) (k := rest)
    (stack := .ptr s.loc :: vs) (vs := vs) link h.enter plan.enter legal ok rfl
    (dispatch h.enter.layout.vector.direct) room
  obtain ⟨leave,retired⟩ := change.block (p := p) (k := again :: k) (vs := vs) h.runtime
  let result := Memory.mk out.blocks m.scopes
  have stop : To p (.live rest (.unit :: vs) out) (.live (test ++ k) vs result) := by
    refine To.step rfl rfl (leave.trans ?_)
    exact To.step (u := .live (.exec .skip :: (test ++ k)) vs result) rfl rfl (Exec.skip _ _)
  exact ⟨result,start.trans (run.trans stop),retired,after.leaveBlock h.runtime,
    charged.leaveBlock h.runtime⟩

end Clear
end Theseus.Library.Mini
