import Theseus.Interface.Cuts

open Theseus Theseus.Interface
namespace TwoOrders

def p : Program := { funcs := [] }
def i : Info := ⟨.int,.prvalue,"sum"⟩
def start (m : Memory) : State :=
  .live [.eval (.binary i "+" (.lit i 1) (.lit i 2))] [] m
def test (m : Memory) : Test := ⟨start m,3⟩

-- Which literal is about to run? The two candidate rules expect the other
-- operand to be 2 and 1 respectively. They share one site in both orders.
def cuts (visible : Bool) (_ : Memory) : Cut := .advance fun s =>
  match s with
  | .live (.eval (.lit _ a) :: _) _ _ =>
    .finish (.ask (0,if visible then [a] else []) (.emit (a+2)) (.emit (a+1)))
  | _ => .finish .closed

theorem machine (m : Memory) : (test m).Holds p :=
  (closes_sound (p := p) (s := start m) (z := 3) (arity := 2) (fuel := 5) rfl).sound

-- Both orders really occur. No policy works if the branch is hidden.
theorem hidden : ¬ ∃ d, ∀ m : Memory, Cut.Derive p d 3 (start m) (cuts false m) := by
  rintro ⟨d,h⟩
  have finite := (Cut.family p [{}] test (cuts false)).mp ⟨d,fun x _ => h x⟩
  exact insufficient (p := p) (qs := [{}]) (test := test) (lib := Cut.library p test (cuts false)) (core := [{}]) (fun _ h => h) (by decide +kernel) finite

-- The same two choices suffice on *every* caller memory.
theorem visible : ∃ d, ∀ m : Memory, Cut.Derive p d 3 (start m) (cuts true m) := by
  apply (Cut.representatives p [{}] test (cuts true)
    (fun m => ⟨{},List.mem_cons_self,fun _ h => h⟩)).mpr
  exact ⟨machine,by decide +kernel⟩

#print axioms visible
#print axioms hidden
end TwoOrders
