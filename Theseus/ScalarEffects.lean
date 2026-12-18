import Theseus.ScalarExecution

namespace Theseus.Scalar

/-! [intro.execution]/10–11. Picking an order does not cure unsequenced
conflicts. Here the grammar instead excludes exposed writes. The only
potentially modifying actions are function invocations. This is a property
of one activation, not a claim about conflicts inside a function body. -/

/-- Calls are separate from caller-side operand evaluation. Neither
constructor includes a still unevaluated argument. -/
inductive Invocation (p : Program) : Action → Prop where
  | nullary : isMethod p f = false → Invocation p (.eval (.call i f []))
  | unary : isMethod p f = false → Invocation p (.apply (.invoke i f) v)

/-- An explicit whitelist. In particular, no arbitrary expression, unary
increment, materialization conversion or assignment can use these rules. -/
inductive Primitive : Action → Prop where
  | lit : Primitive (.eval (.lit i n))
  | var : Primitive (.eval (.var i x))
  | cast : conversion kind → Primitive (.apply (.cast i kind) v)
  | free : isAssign op = false → Primitive (.combine (.free i op) l r)
  | ordered : isAssign op = false → Primitive (.combine (.ordered i op) l r)
  | logical : Primitive (.combine (.logical i need) l r)
  | short : Primitive (.short (.logical i need) l)

/-- Residual syntax includes completed operands. Stored values are not
required to have any particular representation or to denote live objects. -/
inductive Closed (p : Program) : Term → Prop where
  | done : Closed p (.done v)
  | lit : Closed p (.atom (.lit i n))
  | var : Closed p (.atom (.var i x))
  | call : isMethod p f = false → Closed p (.atom (.call i f []))
  | invoke : isMethod p f = false → Closed p t → Closed p (.one (.invoke i f) t)
  | cast : conversion kind → Closed p t → Closed p (.one (.cast i kind) t)
  | binary : join? i op = some j → Closed p l → Closed p r → Closed p (.two j l r)

theorem Form.closed (h : Form p e t) : Closed p t := by
  induction h with
  | lit => exact .lit
  | var => exact .var
  | call _ free => exact .call free
  | cast _ ok _ ih => exact .cast ok ih
  | invoke _ free _ ih => exact .invoke free ih
  | binary _ join _ _ il ir => exact .binary join il ir

private theorem primitive_join (h : join? i op = some j) :
    Primitive (.combine j l r) := by
  unfold join? at h
  split at h
  · rename_i rev
    cases h
    apply Primitive.free
    simp [reversible] at rev
    rcases rev with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst op <;> decide
  split at h
  · rename_i ordered
    cases h
    apply Primitive.ordered
    simp at ordered
    rcases ordered with h | h | h <;> subst op <;> decide
  split at h
  · cases h; exact .logical
  split at h
  · cases h; exact .logical
  contradiction

theorem Closed.ready (closed : Closed p t) (pick : Ready any t a c) :
    (Invocation p a ∨ Primitive a) ∧ ∀ v, Closed p (c.fill v) := by
  induction pick with
  | atom =>
    cases closed with
    | lit => exact ⟨.inr .lit, fun _ => .done⟩
    | var => exact ⟨.inr .var, fun _ => .done⟩
    | call free => exact ⟨.inl (.nullary free), fun _ => .done⟩
  | apply =>
    cases closed with
    | cast ok _ => exact ⟨.inr (.cast ok), fun _ => .done⟩
    | invoke free _ => exact ⟨.inl (.unary free), fun _ => .done⟩
  | combine =>
    cases closed with
    | binary join _ _ => exact ⟨.inr (primitive_join join), fun _ => .done⟩
  | @short j _ _ gate =>
    cases j with
    | free | ordered => contradiction
    | logical => exact ⟨.inr .short, fun _ => .done⟩
  | under _ ih =>
    cases closed with
    | cast ok child => exact ⟨(ih child).1, fun v => .cast ok ((ih child).2 v)⟩
    | invoke free child => exact ⟨(ih child).1, fun v => .invoke free ((ih child).2 v)⟩
  | left _ ih =>
    cases closed with
    | binary j l r => exact ⟨(ih l).1, fun v => .binary j ((ih l).2 v) r⟩
  | right _ _ ih =>
    cases closed with
    | binary j l r => exact ⟨(ih r).1, fun v => .binary j l ((ih r).2 v)⟩

def Frame.closed (p : Program) : Frame ε → Prop
  | .active t => Closed p t
  | .stopped _ => True

theorem Move.effects (move : Move (Ready any) act start s e ending z) (closed : start.closed p) :
    (Invocation p e.action ∨ Primitive e.action) ∧ ending.closed p := by
  cases move with
  | resume pick _ => exact ⟨(Closed.ready closed pick).1, (Closed.ready closed pick).2 _⟩
  | abrupt pick _ => exact ⟨(Closed.ready closed pick).1, trivial⟩

theorem Trace.effects (h : Trace (Ready any) act start s xs ending z) (closed : start.closed p) :
    ending.closed p ∧ ∀ e ∈ xs, Invocation p e.action ∨ Primitive e.action := by
  induction h with
  | refl => exact ⟨closed, by simp⟩
  | cons move _ ih =>
    obtain ⟨effect, next⟩ := move.effects closed
    obtain ⟨last, rest⟩ := ih next
    exact ⟨last, by simpa using And.intro effect rest⟩

/-- From any source term in the grammar, arbitrary effects and arbitrary
returned values preserve the fragment and expose only read-only primitives
outside invocations. This includes both fixed and unrestricted scheduling. -/
theorem Form.effects (form : Form p expr t)
    (h : Trace (Ready any) act (.active t) s xs ending z) :
    ending.closed p ∧ ∀ e ∈ xs, ¬ Invocation p e.action → Primitive e.action := by
  obtain ⟨last, effects⟩ := h.effects (p := p) form.closed
  exact ⟨last, fun e hit => (effects e hit).resolve_left⟩

/-- A local invariant up to (and including) the suspended continuation.
Every live instruction state still carries the *original* memory. -/
private inductive Passive (c : Context) (k : Code) (m : Memory) : State → Prop where
  | lit : Passive c k m (.live (.eval (.lit i n) :: .resumeScalar c :: k) vs m)
  | var : Passive c k m (.live (.eval (.var i x) :: .resumeScalar c :: k) vs m)
  | cast : conversion kind →
      Passive c k m (.live (.cast i kind :: .resumeScalar c :: k) (v :: vs) m)
  | binary : isAssign op = false →
      Passive c k m (.live (.binary i op false :: .resumeScalar c :: k) (r :: l :: vs) m)
  | choose : Passive c k m (.live
      (.choose i [.push (boolean true)] [.push (boolean false)] :: .resumeScalar c :: k) (v :: vs) m)
  | push : Passive c k m (.live (.push v :: .resumeScalar c :: k) vs m)
  | returned : Passive c k m (.live (.resumeScalar c :: k) vs m)
  | fault : Passive c k m (.final (.fault f))

private theorem Primitive.passive (prim : Primitive a) : Passive c k m (launch k vs m (a,c)) := by
  cases prim with
  | lit => exact .lit
  | var => exact .var
  | cast ok => exact .cast ok
  | free ok | ordered ok => exact .binary ok
  | logical => exact .returned
  | short => exact .choose

private theorem Passive.error (i : Info) (f : Fault) : Passive c k m (checked i (.error f)) := by
  cases f <;> exact .fault

private theorem Passive.read : Passive c k m (readVar i x (.resumeScalar c :: k) vs m) := by
  unfold readVar
  cases m.lookup x with
  | ok => exact .returned
  | error f => exact .error i f

private theorem Passive.convert (ok : conversion kind) :
    Passive c k m (applyCast i kind (.resumeScalar c :: k) (v :: vs) m) := by
  have ordinary : (kind == "MaterializeTemporaryExpr") = false := by
    simp [conversion] at ok
    rcases ok with h | h | h | h <;> subst kind <;> decide
  unfold applyCast
  simp only [ordinary, Bool.false_eq_true, ↓reduceIte, pop, bind, Except.bind]
  cases castValue m i.ty kind v with
  | ok => exact .returned
  | error f => exact .error i f

private theorem binary_memory (ok : isAssign op = false)
    (eval : binaryOp m ty op a b = .ok (m', v)) : m' = m := by
  simp only [binaryOp, ok, Bool.false_eq_true, ↓reduceIte] at eval
  cases h : binaryValue m ty op a b <;> rw [h] at eval
  · contradiction
  · cases eval; rfl

private theorem Passive.step (inv : Passive c k m s) (step : Step p .all s u)
    (before : ∀ vs, s ≠ .live (.resumeScalar c :: k) vs m) : Passive c k m u := by
  cases inv with
  | returned => exact False.elim (before _ rfl)
  | fault => cases step
  | lit | push => cases step; exact .returned
  | var => cases step; exact .read
  | cast ok => cases step; exact .convert ok
  | binary ok =>
    cases step with
    | onePastEq => exact .returned
    | applyBinary result =>
      cases result with
      | error _ _ => exact .error _ _
      | ok _ eval => cases binary_memory ok eval; exact .returned
  | choose =>
    cases step with
    | choose sel =>
      cases sel with
      | positive | negative => exact .push
      | error => exact .error _ _

private theorem Segment.passive (h : Segment p c k s u) (inv : Passive c k m s) :
    Passive c k m u := by
  induction h with
  | refl => exact inv
  | step hs _ ih =>
    apply ih (inv.step hs ?_)
    intro vs he
    have eq := congrArg List.length (State.live.inj he).1
    simp at eq
    omega

/-- Every live prefix of a primitive action preserves the entire memory,
including scopes, lifetime generations and pending cleanup. This rules out
a transient write followed by restoration at the return boundary. -/
theorem Primitive.segment_memory (prim : Primitive a)
    (seg : Segment p c k (launch k vs m (a,c)) (.live code stack m')) : m' = m := by
  cases seg.passive prim.passive <;> rfl

theorem Primitive.no_raise (prim : Primitive a)
    (performed : Performs p k vs m a c (.error (.raised ex d scratch)) m') : False := by
  cases performed with
  | raised seg => cases seg.passive prim.passive

/-- Final outcomes carry no memory. In that case the equality follows
from the output convention of Performs.final. The prefix theorem above
establishes preservation for the live states leading to that outcome. -/
theorem Primitive.preserves (prim : Primitive a)
    (performed : Performs p k vs m a c result m') : m' = m := by
  cases performed with
  | returned seg | raised seg => exact prim.segment_memory seg
  | final => rfl

theorem Move.memory (move : Move (Ready any) (Performs p k vs) start m e ending m')
    (closed : start.closed p) : Invocation p e.action ∨ m' = m := by
  rcases (move.effects closed).1 with call | prim
  · exact .inl call
  right
  cases move with
  | resume _ performed | abrupt _ performed => exact prim.preserves performed

/-- A call-free prefix of a region, even one containing calls in a latent
operand, cannot change memory. No hypothesis on called bodies is needed. -/
theorem Trace.memory (h : Trace (Ready any) (Performs p k vs) start m xs ending m')
    (closed : start.closed p) (absent : ∀ e ∈ xs, ¬ Invocation p e.action) : m' = m := by
  induction h with
  | refl => rfl
  | cons move _ ih =>
    have same := (move.memory closed).resolve_left (absent _ (.head _))
    exact (ih (move.effects closed).2 (fun _ hit => absent _ (.tail _ hit))).trans same

end Theseus.Scalar
