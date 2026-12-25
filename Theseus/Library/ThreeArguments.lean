import Theseus.Logic.WordSegment
import Theseus.Logic.JoinedCall

/-! A single invocation of three stable operands suffices for all
six permitted evaluation orders, including when the body unwinds. -/
namespace Theseus.Logic

theorem Segment.call3 {p : Program} {i : Info} {fn : String} {m : Memory}
    {k : Code} {vs : Stack} {stop : State} {word : List RollbackTrace.Event}
    {a b c : Expr} {x y z : Value}
    (run : Segment p (.live (.invoke i fn [0,1,2] :: k) (z :: y :: x :: vs) m) stop word)
    (step : .live (.invoke i fn [0,1,2] :: k) (z :: y :: x :: vs) m ≠ stop)
    (first : Eval p a m x m) (second : Eval p b m y m) (third : Eval p c m z m) :
    Segment p (.live (.eval (.call i fn [a,b,c]) :: k) vs m) stop word := by
  have post (order stack) (hd : gather order stack = ([x,y,z],vs)) :
      Segment p (.live (.invoke i fn order :: k) stack m) stop word := run.reorder step hd
  have all : ∀ xs, xs.Perm [a,b,c].zipIdx →
      Segment p (.live (callCode i fn xs ++ k) vs m) stop word := by
    intro xs perm
    obtain ⟨_,path,hd⟩ := Arguments.stableThree (i := i) (fn := fn) (k := k) (vs := vs)
      first second third perm
    exact path.trans (post _ _ hd)
  apply Segment.next (w := []) (v := word) (fun _ _ => rfl)
  intro u h
  cases h with
  | call => exact all _ (.refl _)
  | callOrder _ perm => exact all _ perm.1

end Theseus.Logic
