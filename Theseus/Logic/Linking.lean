namespace Theseus.Logic

/-- A finite, acyclic list of open proofs. In the extension rule the
new specification must be proved with only the previous environment. -/
inductive Linked : Prop → Prop where
  | empty : Linked True
  | extend {E S : Prop} : Linked E → (E → S) → Linked (E ∧ S)

theorem Linked.close {E goal : Prop} (env : Linked E) (client : E → goal) : goal := by
  have discharge : E := by
    clear client
    induction env with
    | empty => trivial
    | extend _ body ih => exact ⟨ih, body ih⟩
  exact client discharge

theorem Linked.link {A B goal : Prop} (body : A) (spec : A → B) (client : B → goal) : goal :=
  Linked.close ((Linked.empty.extend (fun _ => body)).extend (fun e => spec e.2))
    (fun e => client e.2)

end Theseus.Logic
