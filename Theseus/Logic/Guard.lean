import Theseus.Logic.GuardExit

namespace Theseus.Logic.Guard

/-- Modular proof of the actual translated function. The two parameter
loads rejoin before the branch. Both continuations consume the same
single lexical obligation and return the actual caller memory. -/
theorem attempt_link (construct : Constructor) (destroy : Destructor)
    (bump : Bump restore) : Attempt := by
  intro i order args k vs c n a b gatherOK noEsc fit room _ _
  have start := invoke_attempt i order args k vs c n a b gatherOK
  have init := (construct c n a b
    (.exec statements[1]! :: .exec statements[2]! :: suffix k) vs).1
  have call := (borrow bump c n a b fit room
    (.exec statements[2]! :: suffix k) vs).1
  have test := compare_params c n a b (suffix k) vs
  refine (start.trans (init.trans (call.trans test))).trans (w := [event]) ?_
  by_cases lt : a < b
  · rw [resume, ite_eq_left lt, decide_eq_true lt]
    exact (throw_cleanup c n a b k vs noEsc).trans (discharge destroy c n a b k vs true)
  · rw [resume, ite_eq_right lt, decide_eq_false lt]
    exact (return_cleanup c n a b k vs).trans (discharge destroy c n a b k vs false)

theorem attempt_body : Bump restore → Attempt :=
  attempt_link constructor_body destructor_body

/-- Both exits restore the original integer before resuming the caller.
The exceptional continuation carries the value in a live exception
object, independently of local y and the released guard. -/
theorem resume_post (c : Caller) (n a b : Int) (k : Code) (vs : Stack) :
    match resume c n a b k vs with
    | .live code stack m =>
      HasInt m x (c.cell n) n ∧ m.blocks[2]? = some c.left ∧ m.blocks[3]? = some c.right ∧
      m.scopes = c.scopes ∧
      (if a < b then code = .propagate ex :: k ∧ stack = vs ∧
         m.load ex.loc = .ok (.num (n+1))
       else code = k ∧ stack = .num (n+1) :: vs)
    | .final _ => False := by
  unfold resume
  by_cases lt : a < b
  · simp only [ite_eq_left lt]
    exact ⟨⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,trivial,trivial,rfl⟩
  · simp only [ite_eq_right lt]
    exact ⟨⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,trivial,trivial⟩

end Theseus.Logic.Guard

namespace Theseus.Logic
open RollbackTrace

/-- A finite prefix either leaves a residual proof up to the same cut,
or it already contains the cut followed by a prefix of the caller. -/
theorem Segment.prefix {p : Program} {s t u : State} {v w : List Event}
    (h : Segment p s t w) (run : Walk p .all s v u) :
    (∃ rest, w = v ++ rest ∧ Segment p u t rest) ∨
    (Walk p .all s w t ∧ ∃ rest, v = w ++ rest ∧ Walk p .all t rest u) := by
  induction h generalizing v with
  | refl => exact .inr ⟨.refl,v,rfl,run⟩
  | next obs advance ih =>
    cases run with
    | refl => exact .inl ⟨_,rfl,.next obs advance⟩
    | cons step rest =>
      rcases ih _ step rest with ⟨tail,eq,last⟩ | ⟨part,tail,eq,last⟩
      · exact .inl ⟨tail,by rw [obs _ step,eq,List.append_assoc],last⟩
      · rw [← obs _ step]
        exact .inr ⟨.cons step part,tail,by rw [eq,List.append_assoc],last⟩

/-- Split any supplied completion at a proved cut. No completion is
assumed by Segment itself. -/
theorem Segment.factor {p : Program} {s t : State} {v w : List Event} {o : Outcome}
    (h : Segment p s t w) (run : Walk p .all s v (.final o)) :
    Walk p .all s w t ∧ ∃ rest, v = w ++ rest ∧ Walk p .all t rest (.final o) := by
  induction h generalizing v with
  | refl => exact ⟨.refl,v,rfl,run⟩
  | next obs _ ih =>
    cases run with
    | cons step rest =>
      obtain ⟨part, tail, rfl, last⟩ := ih _ step rest
      rw [← obs _ step]
      exact ⟨.cons step part,tail,(List.append_assoc ..).symm,last⟩

namespace Guard

/-- At any point before the caller resumes, entry has either not yet
happened or happened exactly once. After the cut, extra observations
belong to the caller. This does not require the caller to terminate. -/
theorem attempt_prefix (spec : Attempt) (i : Info) (order : List Nat) (args : Stack)
    (k : Code) (vs : Stack) (c : Caller) (n a b : Int)
    (argsOK : gather order args = ([.loc x,.num a,.num b],vs))
    (allowed : escapesCleanup ex k = false) (fit : Fits n) (room : n < 2147483647)
    (ha : Fits a) (hb : Fits b) {v : List Event} {u : State}
    (run : Walk restore .all (.live (.invoke i fn order :: k) args (c.mem n)) v u) :
    (v = [] ∧ Segment restore u (resume c n a b k vs) [event]) ∨
    (v = [event] ∧ To restore u (resume c n a b k vs)) ∨
    (Walk restore .all (.live (.invoke i fn order :: k) args (c.mem n)) [event]
      (resume c n a b k vs) ∧
      ∃ rest, v = [event] ++ rest ∧ Walk restore .all (resume c n a b k vs) rest u) := by
  have verified := spec i order args k vs c n a b argsOK allowed fit room ha hb
  rcases verified.prefix run with ⟨tail,eq,last⟩ | past
  · cases v with
    | nil =>
      change [event] = tail at eq
      subst tail
      exact .inl ⟨rfl,last⟩
    | cons e es =>
      simp only [List.cons_append, List.cons.injEq, eq_comm (a := []), List.append_eq_nil_iff] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      exact .inr (.inl ⟨rfl,last⟩)
  · exact .inr (.inr past)

/-- Recover the exact singleton observation before control resumes in
the caller, even if that caller later destroys other guards. -/
theorem attempt_complete (spec : Attempt) (i : Info) (order : List Nat) (args : Stack)
    (k : Code) (vs : Stack) (c : Caller) (n a b : Int)
    (argsOK : gather order args = ([.loc x,.num a,.num b],vs))
    (allowed : escapesCleanup ex k = false) (fit : Fits n) (room : n < 2147483647)
    (ha : Fits a) (hb : Fits b) {v : List Event} {o : Outcome}
    (run : Walk restore .all (.live (.invoke i fn order :: k) args (c.mem n)) v (.final o)) :
    ∃ code stack m rest,
      Walk restore .all (.live (.invoke i fn order :: k) args (c.mem n)) [event]
        (.live code stack m) ∧
      v = [event] ++ rest ∧ Walk restore .all (.live code stack m) rest (.final o) ∧
      m.load (.loc x) = .ok (.num n) ∧
      m.blocks[obj.block]? = some none ∧ m.blocks[saved.block]? = some none ∧
      (if a < b then code = .propagate ex :: k ∧ stack = vs ∧ m.load ex.loc = .ok (.num (n+1))
       else code = k ∧ stack = .num (n+1) :: vs) := by
  have verified := spec i order args k vs c n a b argsOK allowed fit room ha hb
  obtain ⟨part, rest, word, last⟩ := verified.factor run
  by_cases lt : a < b
  · rw [resume, ite_eq_left lt] at part last
    refine ⟨_,_,_,rest,part,word,last,rfl,rfl,rfl,?_⟩
    rw [ite_eq_left lt]
    exact ⟨rfl,rfl,rfl⟩
  · rw [resume, ite_eq_right lt] at part last
    refine ⟨_,_,_,rest,part,word,last,rfl,rfl,rfl,?_⟩
    rw [ite_eq_right lt]
    exact ⟨rfl,rfl⟩

end Guard
end Theseus.Logic
