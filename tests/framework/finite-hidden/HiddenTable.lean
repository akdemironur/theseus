import Theseus.Framework.FiniteAPI

/-! Hide both the represented subset of abstract states and its concrete coding.
    Only the finite public behavior and the linked program are parameters. -/
namespace Theseus.Framework.Finite

/-- No public projection takes a representation as input. -/
structure Contract (S A : Type) where
  raw : Int
  initial : S
  create : String
  created : Int
  actions : List A
  name : A → String
  next : A → S → S × Int
  release : String
  released : S → Int

variable {S A : Type} {view : Contract S A} {p : Program}

def Contract.install (view : Contract S A) (states : List S) (code : S → Int) : Model S A :=
  ⟨view.raw,states,code,view.initial,view.create,view.created,
    view.actions,view.name,view.next,view.release,view.released⟩

/-- One representation is used for all calls in a sequence. -/
def Hidden (view : Contract S A) (p : Program) : Prop :=
  ∃ states code, Interface (view.install states code) p

theorem Hidden.use {Q : Prop} (publicAPI : Hidden view p)
    (client : ∀ states code, Interface (view.install states code) p → Q) : Q := by
  obtain ⟨states,code,operations⟩ := publicAPI
  exact client states code operations

theorem Hidden.pack {states : List S} {code : S → Int}
    (operations : Interface (view.install states code) p) : Hidden view p :=
  ⟨states,code,operations⟩

end Theseus.Framework.Finite
