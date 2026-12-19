import LifetimeBranch

noncomputable section
namespace Transfer.Lifetime
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method Library.OneField

variable {p : Program} {m : Memory} {a : Item} {x : Int}

/-- The guard runs with the newly allocated scalar in memory, including
on the rollback path. The old member remains readable until commitment. -/
theorem invoke (link : Header.Linked library p) (h : Ready m a)
    (room : m.blocks.size + 4 ≤ 2^31)
    {order : List Nat} {stack vs : Stack} {i : Info} {k : Code}
    (given : gather order stack = ([.ptr (site a).loc,.num x],vs))
    (ordinary : Object.Ordinary k) :
    To p (.live (.invoke i submit.name order :: k) stack m)
      (.live k (.unit :: vs) (post m a x)) := by
  suffices ∀ {ss : List Stmt},
      (action.link link).fn = ⟨submit.name,
        ⟨"this",.ptr (.record shape.name),false⟩ :: (Arg.val input x).params,.void,.seq [.block ss],false⟩ →
      Flow p ss (activation m a x).enter (beforeEnd m a x) →
      To p (.live (.invoke i submit.name order :: k) stack m)
        (.live k (.unit :: vs) (post m a x)) by
    apply this rfl
    have name : (activation m a x).lookup input = .ok (.loc ⟨m.blocks.size+1,0⟩) := by
      simp [activation,Fresh.base,frame,scope,Arg.names,Memory.lookup,List.lookup]
      rfl
    have arg : Slot (activation m a x) ⟨m.blocks.size+1,0⟩
        (param .int (.num x)) 0 .int .live (.num x) := Fresh.valSlot h.runtime
    have distinct : proposal ≠ input := by decide
    have free : proposal ≠ "this" := by decide
    have size := activationSize m a x
    refine Flow.next (Fresh.declare (m := activation m a x) (id := proposal) rfl
      (by rw [size]; omega) (by rw [size]; omega) distinct name arg) ?_
    refine Flow.one ?_
    refine choose (hit := decide (x > 9)) ?_ ?_
    · exact Eval.binary (Trial.argument distinct name arg) Eval.lit rfl rfl rfl rfl
    by_cases accept : x > 9
    · rw [decide_eq_true accept,ite_eq_left rfl,beforeEnd,ite_eq_left accept]
      refine braced (Flow.next (removeOld h ?_) ?_)
      · have view := Fresh.project (x := x) (liftField h.access x) (trialSelf h.access x) free
        exact (Trial.inner view).read (Trial.inside (Fresh.slot (liftField h.access x).cell))
          (by intro eq; cases eq)
      rw [receive h x]
      refine Flow.one (Trial.replace (liftField h.stale x) (trialSelf h.stale x) free ?_)
      exact Trial.readLocal (m := activation (dropped m (point a)) a x)
        (by rw [activationSize]; omega) (liftField h.stale x).cell.runtime
    rw [decide_eq_false accept,ite_eq_right (by decide),beforeEnd,ite_eq_right accept]
    refine braced (Flow.one (Trial.releaseNew ?_))
    exact Trial.readLocal (m := activation m a x) (by rw [size]; omega) arg.runtime
  intro ss defn run
  have found := (action.link link).found
  rw [defn] at found
  have root := h.access.direct
  refine (Library.Method.enter (arg := .val input x) (fn := submit.name) rfl found ordinary h.runtime
    (by change m.blocks.size + 2 ≤ _; omega) trivial root.mostDerived (root.checkCall (.inl rfl))
    root.recordName given).trans ?_
  exact Arguments.seq.trans (Arguments.block.trans ((run _ _).trans (finish m a x)))

end Transfer.Lifetime
