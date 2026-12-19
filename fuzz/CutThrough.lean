import Theseus.Framework.OrderedRef
import Theseus.Framework.ActivationMode

namespace Theseus.Framework.Cut
open Logic Logic.Source RollbackTrace Resumption

def Through (p : Program) (s : State) (word : Word)
    (require : Code → Stack → Memory → Prop) : Prop :=
  ∀ o, Walk p .all s word (.final o) →
    ∃ k vs m, Walk p .all s word (.live k vs m) ∧
      Walk p .all (.live k vs m) [] (.final o) ∧ require k vs m

variable {p : Program} {s t : State} {w v : Word} {o : Outcome}
  {Q : Code → Stack → Memory → Prop}
  {m : Memory} {k : Code} {vs : Stack} {a b : Addr} {y : Int} {block : Block}

/-- Decompose a completion at the end of a segment. -/
theorem splitAt (h : Segment p s t w) (run : Walk p .all s v (.final o)) :
    Walk p .all s w t ∧ ∃ tail, v = w ++ tail ∧ Walk p .all t tail (.final o) := by
  induction h generalizing v with
  | refl => exact ⟨.refl,v,rfl,run⟩
  | next obs _ ih =>
    cases run with
    | cons step rest =>
      obtain ⟨part, tail, rfl, last⟩ := ih _ step rest
      rw [← obs _ step]
      exact ⟨.cons step part,tail,(List.append_assoc ..).symm,last⟩

theorem Through.arrive (path : Segment p s (.live k vs m) w) (holds : Q k vs m) :
    Through p s w Q := by
  intro _ run
  obtain ⟨first,tail,eq,last⟩ := splitAt path run
  have done : tail = [] := by simpa using eq.symm
  subst tail
  exact ⟨k,vs,m,first,last,holds⟩

theorem Through.step (path : To p s t) (next : Through p t w Q) :
    Through p s w Q := by
  intro _ run
  obtain ⟨first,_,rfl,after⟩ := splitAt path run
  obtain ⟨_,_,_,part,rest⟩ := next _ after
  exact ⟨_,_,_,first.trans part,rest⟩

theorem Through.call {site i j l r f : Info} {name refId countId : String}
    (refAt : m.lookup refId = .ok (.loc a)) (counterAt : m.lookup countId = .ok (.loc b))
    (counter : HasInt m b block y)
    (ty₁ : i.ty = .int) (ty₂ : l.ty = .int)
    (first : m.modifiable (.loc b) = .ok ())
    (second : (putInt m b block (y+1)).modifiable (.loc b) = .ok ())
    (fits₁ : Fits (y+1)) (fits₂ : Fits (y+1+1))
    (invoke : ∀ order args,
      gather order args = ([.loc a,.num y,.num (y+1)],vs) ∨
      gather order args = ([.loc a,.num (y+1),.num y],vs) →
      Through p (.live (.invoke site name order :: k) args (twice m b block y)) w Q) :
    Through p (.live (.eval (.call site name
      [.var f refId,inc i j countId,inc l r countId]) :: k) vs m) w Q := by
  have one {q t : Info} (ty : q.ty = .int) :
      Eval p (inc q t countId) m (.num y) (putInt m b block (y+1)) :=
    Eval.postinc (Eval.var counterAt) ty first counter.load fits₁ (counter.write _)
  have two {q t : Info} (ty : q.ty = .int) :
      Eval p (inc q t countId) (putInt m b block (y+1)) (.num (y+1)) (twice m b block y) :=
    Eval.postinc (Eval.var counterAt) ty second (counter.put (y+1)).load fits₂
      ((counter.put (y+1)).write _)
  refine Arguments.call3 (C := fun s => Through p s w Q)
    (fun _ _ h rest => rest.step h) ?_
    (Eval.var refAt) (Eval.var (m := putInt m b block (y+1)) refAt)
    (Eval.var (m := twice m b block y) refAt)
    (one ty₁) (one ty₂) (two ty₁) (two ty₂) invoke
  intro choices _ run
  cases run with
  | cons step rest =>
    obtain ⟨_,_,_,part,post⟩ := choices _ step _ rest
    exact ⟨_,_,_,.cons step part,post⟩

theorem Through.main {body : Stmt}
    (entry : initial p = .live [.exec body,.endCall "main" .int] [] {})
    (next : Through p (.live [.exec body,.endCall "main" .int] [] {}) w Q) :
    Through p (initial p) w Q := entry.symm ▸ next

macro "cpp_before_call" : tactic =>
  `(tactic| focus
    refine Through.main rfl ?_
    repeat first
      | refine Through.step Arguments.block ?_
      | refine Through.step Arguments.seq ?_
      | refine Through.step Arguments.attempt ?_
      | refine Through.step (Arguments.declLit rfl rfl) ?_
      | refine Through.step (Arguments.declCall rfl) ?_
    apply Through.call
    case refAt => cpp_scope_eq
    case counterAt => cpp_scope_eq
    case counter => cpp_live_int
    case ty₁ => rfl
    case ty₂ => rfl
    case first => rfl
    case second => rfl
    case fits₁ => unfold Fits; decide +kernel
    case fits₂ => unfold Fits; decide +kernel)

end Theseus.Framework.Cut
