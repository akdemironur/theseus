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
    have mem := mem_permutations_iff.mpr hp
    change xs ∈ [[(a,0),(b,1),(c,2)],[(b,1),(a,0),(c,2)],
      [(b,1),(c,2),(a,0)],[(a,0),(c,2),(b,1)],
      [(c,2),(a,0),(b,1)],[(c,2),(b,1),(a,0)]] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (first _ _).trans ((second _ _).trans
        ((third (.invoke _ _ _ _)).follow (call _ _ rfl)))
    · exact (second _ _).trans ((first _ _).trans
        ((third (.invoke _ _ _ _)).follow (call _ _ rfl)))
    · exact (second _ _).trans ((third (.eval _ _)).follow
        ((first' _ _).trans (call _ _ rfl)))
    · exact (first _ _).trans ((third (.eval _ _)).follow
        ((second' _ _).trans (call _ _ rfl)))
    · exact (third (.eval _ _)).follow
        ((first' _ _).trans ((second' _ _).trans (call _ _ rfl)))
    · exact (third (.eval _ _)).follow
        ((second' _ _).trans ((first' _ _).trans (call _ _ rfl)))
  apply Segment.next (w := []) (v := w) (fun _ _ => rfl)
  intro u h
  cases h with
  | call => exact all _ (.refl _)
  | callOrder _ perm => exact all _ perm.1

end Theseus.Logic
