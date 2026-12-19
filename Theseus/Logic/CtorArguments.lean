import Theseus.Logic.WordSegment

namespace Theseus.Logic
open RollbackTrace

variable {p : Program} {t : State} {w : Word} {k : Code} {vs : Stack}
  {m out : Memory} {i : Info}

/-- Either an argument remains to be evaluated or all arguments
have been gathered for construction. Neither is a storage destination. -/
inductive CtorSite : Code → Prop where
  | eval (e : Expr) (k : Code) : CtorSite (.eval e :: k)
  | construct (i : Info) (f : String) (order : List Nat) (k : Code) :
    CtorSite (.construct i f order :: k)

/-- All six permitted evaluation orders. The last formal has a
storage effect and an observation word. The first two remain stable
across that effect. The launch itself is silent. -/
theorem Arguments.ctor3_last {x y z : Value} {a b c : Expr} {fn : String}
    (first : Eval p a m x m) (second : Eval p b m y m)
    (first' : Eval p a out x out) (second' : Eval p b out y out)
    (third : ∀ {k vs}, CtorSite k →
      Segment p (.live (.eval c :: k) vs m) (.live k (z :: vs) out) w)
    (call : ∀ order stack, gather order stack = ([x,y,z],vs) →
      To p (.live (.construct i fn order :: k) stack out) t) :
    Segment p (.live (.eval (.construct i fn [a,b,c]) :: k) vs m) t w := by
  have all : ∀ xs, xs.Perm [a,b,c].zipIdx →
      Segment p (.live (ctorCode i fn xs ++ k) vs m) t w := by
    intro xs hp
    have mem := mem_permutations_iff.mpr hp
    change xs ∈ [[(a,0),(b,1),(c,2)],[(b,1),(a,0),(c,2)],
      [(b,1),(c,2),(a,0)],[(a,0),(c,2),(b,1)],
      [(c,2),(a,0),(b,1)],[(c,2),(b,1),(a,0)]] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (first _ _).trans ((second _ _).trans
        ((third (.construct _ _ _ _)).follow (call _ _ rfl)))
    · exact (second _ _).trans ((first _ _).trans
        ((third (.construct _ _ _ _)).follow (call _ _ rfl)))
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
  | construct => exact all _ (.refl _)
  | ctorOrder _ _ perm => exact all _ perm

end Theseus.Logic
