import Theseus.Library.Dynamic.Results

open Theseus Theseus.Logic Theseus.Library.Dynamic

example : Header.Linked library program := linked
example : VerifiedMain program (· = 30) (fun _ => False) := verified
example : OutcomeOf program (.normal 30) := witness

-- Returning the first interior element without reversing the slice is wrong.
example : ¬ VerifiedMain program (· = 10) (fun _ => False) :=
  wrong_result (by decide)

-- An entry claiming the offset was zero cannot justify this program.
example : ¬ Client.Entry program layout source.fn [7,10,20,30,9] 0 3 1 := by
  intro wrong
  have same := entry.symm.trans wrong
  have index := congrArg (fun state => match state with
    | State.live (.exec (.block (_ :: .eval (.call _ _
        (.binary _ "+" _ (.lit _ z) :: _)) :: _)) :: _) _ _ => z
    | _ => 0) same
  exact (by decide : (1 : Int) ≠ 0) index
