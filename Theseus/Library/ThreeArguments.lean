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
    have mem := mem_permutations_iff.mpr perm
    change xs ∈ [[(a,0),(b,1),(c,2)],[(b,1),(a,0),(c,2)],
      [(b,1),(c,2),(a,0)],[(a,0),(c,2),(b,1)],
      [(c,2),(a,0),(b,1)],[(c,2),(b,1),(a,0)]] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (first _ _).trans ((second _ _).trans ((third _ _).trans (post _ _ rfl)))
    · exact (second _ _).trans ((first _ _).trans ((third _ _).trans (post _ _ rfl)))
    · exact (second _ _).trans ((third _ _).trans ((first _ _).trans (post _ _ rfl)))
    · exact (first _ _).trans ((third _ _).trans ((second _ _).trans (post _ _ rfl)))
    · exact (third _ _).trans ((first _ _).trans ((second _ _).trans (post _ _ rfl)))
    · exact (third _ _).trans ((second _ _).trans ((first _ _).trans (post _ _ rfl)))
  apply Segment.next (w := []) (v := word) (fun _ _ => rfl)
  intro u h
  cases h with
  | call => exact all _ (.refl _)
  | callOrder _ perm => exact all _ perm.1

end Theseus.Logic
