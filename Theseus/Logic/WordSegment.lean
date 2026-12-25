import Theseus.Logic.WP
import Theseus.Logic.Rules

/-! Composition for nonempty lifetime observations. In particular
the adoption of a base with a trivial destructor is still observed. -/
namespace Theseus.Logic
open CoreLife (outgoing)
open RollbackTrace

variable {p : Program} {s t u : State} {w : Word} {k code : Code} {vs stack : Stack}
  {m mid out : Memory} {e : Expr} {v : Value} {i : Info} {ctor : String}

theorem Segment.lead (step : outgoing p (.live k vs m) = [u])
    (silent : observe (.live k vs m) u = []) (tail : Segment p u t w) :
    Segment p (.live k vs m) t w :=
  (Segment.one step silent).trans tail

theorem Segment.follow (head : Segment p s u w) (tail : To p u t) :
    Segment p s t w := by simpa using head.trans tail

theorem Segment.emit (step : outgoing p (.live k vs m) = [u])
    (seen : observe (.live k vs m) u = w) (tail : To p u t) :
    Segment p (.live k vs m) t w :=
  (Segment.one step seen).follow tail

def EvalWord (p : Program) (e : Expr) (m : Memory) (v : Value) (out : Memory)
    (word : Word) : Prop :=
  ∀ k vs, Segment p (.live (.eval e :: k) vs m) (.live k (v :: vs) out) word

theorem EvalWord.constructOne (arg : EvalWord p e m v mid w)
    (launch : launchCtor p i ctor [0] k (v :: vs) mid false = .live code stack out) :
    Segment p (.live (.eval (.construct i ctor [e]) :: k) vs m)
      (.live code stack out) w := by
  have rest : Segment p (.live (.eval e :: .construct i ctor [0] :: k) vs m)
      (.live code stack out) w := by
    refine (arg _ _).follow (Segment.one ?_ rfl)
    exact congrArg (fun s => [s]) launch
  apply Segment.next (w := []) (v := w) (fun _ _ => rfl)
  intro t h
  cases h with
  | construct => exact rest
  | ctorOrder _ _ perm =>
    have eq := List.perm_singleton (a := (e,0)) |>.mp perm
    subst_vars
    exact rest

/-- Either an argument remains to be evaluated or all arguments
have been gathered for invocation. Neither is a storage destination. -/
inductive ArgumentSite : Code → Prop where
  | eval (e : Expr) (k : Code) : ArgumentSite (.eval e :: k)
  | invoke (i : Info) (f : String) (order : List Nat) (k : Code) :
    ArgumentSite (.invoke i f order :: k)

/-- Evaluate three arguments up to the final instruction. Only the third
formal may change memory or emit observations. The enclosing rule supplies
the permitted continuations and handles the instruction after gathering. -/
theorem Arguments.evalThree {x y z : Value} {a b c : Expr} {xs : List (Expr × Nat)}
    {site : Code → Prop} (finish : List Nat → Instr)
    (eval : ∀ e k, site (.eval e :: k)) (done : ∀ order k, site (finish order :: k))
    (first : Eval p a m x m) (second : Eval p b m y m)
    (first' : Eval p a out x out) (second' : Eval p b out y out)
    (third : ∀ {k vs}, site k →
      Segment p (.live (.eval c :: k) vs m) (.live k (z :: vs) out) w)
    (perm : xs.Perm [a,b,c].zipIdx) :
    ∃ stack, Segment p (.live (xs.map (fun a => .eval a.1) ++ [finish (xs.map Prod.snd)] ++ k) vs m)
      (.live (finish (xs.map Prod.snd) :: k) stack out) w ∧
      gather (xs.map Prod.snd) stack = ([x,y,z],vs) := by
  have mem := mem_permutations_iff.mpr perm
  change xs ∈ [[(a,0),(b,1),(c,2)],[(b,1),(a,0),(c,2)],
    [(b,1),(c,2),(a,0)],[(a,0),(c,2),(b,1)],
    [(c,2),(a,0),(b,1)],[(c,2),(b,1),(a,0)]] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_, (first _ _).trans ((second _ _).trans (third (done _ _))), rfl⟩
  · exact ⟨_, (second _ _).trans ((first _ _).trans (third (done _ _))), rfl⟩
  · exact ⟨_, (second _ _).trans ((third (eval _ _)).follow (first' _ _)), rfl⟩
  · exact ⟨_, (first _ _).trans ((third (eval _ _)).follow (second' _ _)), rfl⟩
  · exact ⟨_, (third (eval _ _)).follow ((first' _ _).trans (second' _ _)), rfl⟩
  · exact ⟨_, (third (eval _ _)).follow ((second' _ _).trans (first' _ _)), rfl⟩

/-- Stable operands give a silent segment ending immediately before invocation. -/
theorem Arguments.stableThree {x y z : Value} {a b c : Expr} {xs : List (Expr × Nat)} {fn : String}
    (first : Eval p a m x m) (second : Eval p b m y m) (third : Eval p c m z m)
    (perm : xs.Perm [a,b,c].zipIdx) :
    ∃ stack, To p (.live (callCode i fn xs ++ k) vs m)
      (.live (.invoke i fn (xs.map Prod.snd) :: k) stack m) ∧
      gather (xs.map Prod.snd) stack = ([x,y,z],vs) :=
  Arguments.evalThree (.invoke i fn) ArgumentSite.eval (ArgumentSite.invoke i fn)
    first second first second (fun _ => third _ _) perm

/-- All six permitted evaluation orders. The last formal has a
storage effect and an observation word. The first two remain stable
across that effect. The invocation itself may be silent. -/
theorem Arguments.call3_last {x y z : Value} {a b c : Expr} {fn : String}
    (first : Eval p a m x m) (second : Eval p b m y m)
    (first' : Eval p a out x out) (second' : Eval p b out y out)
    (third : ∀ {k vs}, ArgumentSite k →
      Segment p (.live (.eval c :: k) vs m) (.live k (z :: vs) out) w)
    (call : ∀ order stack, gather order stack = ([x,y,z],vs) →
      To p (.live (.invoke i fn order :: k) stack out) t) :
    Segment p (.live (.eval (.call i fn [a,b,c]) :: k) vs m) t w := by
  have all : ∀ xs, xs.Perm [a,b,c].zipIdx →
      Segment p (.live (callCode i fn xs ++ k) vs m) t w := by
    intro xs hp
    obtain ⟨_,path,hd⟩ := Arguments.evalThree (k := k) (vs := vs) (.invoke i fn)
      ArgumentSite.eval (ArgumentSite.invoke i fn) first second first' second' third hp
    exact path.follow (call _ _ hd)
  apply Segment.next (w := []) (v := w) (fun _ _ => rfl)
  intro u h
  cases h with
  | call => exact all _ (.refl _)
  | callOrder _ perm => exact all _ perm.1

end Theseus.Logic
