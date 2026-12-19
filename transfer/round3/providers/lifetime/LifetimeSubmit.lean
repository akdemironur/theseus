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
    To p (.live (.invoke i request.name order :: k) stack m)
      (.live k (.unit :: vs) (post m a x)) := by
  suffices ∀ {ss : List Stmt},
      (action.link link).fn = ⟨request.name,
        ⟨"this",.ptr (.record shape.name),false⟩ :: (Arg.val input x).params,.void,.seq [.block ss],false⟩ →
      Flow p ss (activation m a x).enter (beforeEnd m a x) →
      To p (.live (.invoke i request.name order :: k) stack m)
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
    have guard : (activation m a x).blocks[0]? = some none :=
      (Library.Method.prior (cls := shape.name) (a := (site a).loc) (arg := .val input x)
        (Array.getElem?_eq_some_iff.mp h.zero).choose).trans h.zero
    have reserved : (Fresh.memory (activation m a x) proposal x).blocks[0]? = some none :=
      (Fresh.prior proposal x (m := activation m a x)
        (Array.getElem?_eq_some_iff.mp guard).choose).trans guard
    refine choose (hit := !(point a).isNone) ?_ ?_
    · apply NullTest.nonempty (Pointer.valid h.lease) reserved rfl (fun _ _ => rfl)
      · have view := Fresh.project (x := x) (liftField h.access x) (trialSelf h.access x) free
        exact view.read (Fresh.slot (liftField h.access x).cell) (by intro eq; cases eq)
      · exact MethodBody.nullValue rfl
    have test : (point a).isNone = a.model.isNone := by simp [point]
    rw [beforeEnd,test]
    cases old : a.model with
    | none =>
      have vacant : ¬ (!(none : Model).isNone) = true := Bool.false_ne_true
      rw [ite_eq_right vacant,ite_eq_left (show (none : Model).isNone = true from rfl)]
      have unchanged : dropped m (point a) = m := by simp [point,old,dropped]
      rw [receive h x,unchanged]
      refine braced (Flow.one (Trial.replace (liftField h.access x) (trialSelf h.access x) free ?_))
      exact Trial.readLocal (m := activation m a x) (by rw [size]; omega) arg.runtime
    | some val =>
      have occupied : ¬(some val).isNone = true := Bool.false_ne_true
      rw [ite_eq_left (show (!(some val).isNone) = true from rfl),ite_eq_right occupied]
      refine braced (Flow.next (removeOld h ?_) ?_)
      · have view := Fresh.project (x := x) (liftField h.access x) (trialSelf h.access x) free
        exact (Trial.inner view).read (Trial.inside (Fresh.slot (liftField h.access x).cell))
          (by intro eq; cases eq)
      refine Flow.next (mid := (Fresh.memory (activation (putPtr m a none) a x) proposal x).enter)
        ?_ (Flow.one (Trial.releaseNew ?_))
      · rw [clearField h x]
        exact Trial.replace (liftField h.stale x) (trialSelf h.stale x) free
          (MethodBody.nullValue rfl)
      have rt : (putPtr m a none).constantFloor = none := dropped_runtime h.runtime (point a)
      exact Trial.readLocal (m := activation (putPtr m a none) a x)
        (by rw [activationSize]; omega)
        (Fresh.valSlot (cls := shape.name) (a := (site a).loc) (input := input) (x := x) rt).runtime
  intro ss defn run
  have found := (action.link link).found
  rw [defn] at found
  have root := h.access.direct
  refine (Library.Method.enter (arg := .val input x) (fn := request.name) rfl found ordinary h.runtime
    (by change m.blocks.size + 2 ≤ _; omega) trivial root.mostDerived (root.checkCall (.inl rfl))
    root.recordName given).trans ?_
  exact Arguments.seq.trans (Arguments.block.trans ((run _ _).trans (finish m a x)))

end Transfer.Lifetime
