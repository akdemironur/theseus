import Theseus.Repairability.Contract

namespace Theseus.Repairability

/-- Every caller step decreases the rank, including the step that substitutes
    a scalar answer for an editable call. All evaluation orders must succeed.
    The rank may depend on the input and is independent of search limits. -/
def Carries (p : Program) (names : List String) (view : Lens)
    (answer : Key → Int) (want : Int) (start : State) : Prop :=
  ∃ R : State → Nat → Prop, (∃ n, R start n) ∧
    ∀ s n, R s n →
      match s with
      | .final o => o = .normal want
      | .live k vs m =>
        let u := State.live k vs m
        match view u with
        | some (key,resume) =>
          ∃ t, resume (answer key,[]) = some t ∧ ∃ j < n, R t j
        | none =>
          (match k with | .invoke _ f _ :: _ => f ∉ names | _ => True) ∧
          (∃ t, Step p .all u t) ∧
          ∀ t, Step p .all u t → RollbackTrace.observe u t = [] ∧ ∃ j < n, R t j

/-- The caller may send a fixed-width message computed from the visible call
    and the original entry arguments. The callee gets the call and message.
    Both functions are shared by all inputs, call sites and evaluation orders.
    They describe an information channel, without requiring a C++ implementation. -/
def CanSend (p : Program) (names : List String) (view : Lens) (start : List Int → State)
    (inputs : List (List Int × Int)) (bits : Nat) : Prop :=
  ∃ encode : Key → List Int → Fin (2 ^ bits), ∃ decode : Key → Fin (2 ^ bits) → Int,
    ∀ q ∈ inputs, Carries p names view (fun k => decode k (encode k q.1)) q.2 (start q.1)

def MinimumBits (p : Program) (names : List String) (view : Lens) (start : List Int → State)
    (inputs : List (List Int × Int)) (bits : Nat) : Prop :=
  CanSend p names view start inputs bits ∧
    ∀ b < bits, ¬ CanSend p names view start inputs b

end Theseus.Repairability
