import Theseus.Logic.Indexed
import Theseus.Library.Concurrent.Machine
import Theseus.Logic.WP

/-! An abstract client instantiates the worker instructions, an abstract
operation and a spatial representation. The only premises involving
instructions are obligations to implement a single call, setup and teardown. -/
noncomputable section
namespace Theseus.Library.Concurrent
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {O A X : Type}

structure Model (O A X : Type) where
  start : X
  apply : Bool → O → Int → X → (A × Int) × X
  eligible : O → Prop
  cost : Nat
  finalCost : Nat

/-- Phase order and the projection of all completed critical sections.
Pending invocations keep their original arguments in the worker state. -/
inductive Trace (c : Source O A) (d : Model O A X) : Workers O A → Log O A → X → Prop
  | empty : Trace c d c.workers [] d.start
  | call {ws h x t op os} : Trace c d ws h x → (ws t).pc = .idle →
      (ws t).todo = op :: os →
      Trace c d (update ws t ((ws t).invoke op))
        (h ++ [.call t (ws t).seq (ws t).last op]) x
  | commit {ws h x t op a z y} : Trace c d ws h x → (ws t).pc = .wait op →
      d.apply t op (ws t).last x = ((a,z),y) →
      Trace c d (update ws t ((ws t).save a z)) (h ++ [.commit t (ws t).seq a]) y
  | ret {ws h x t a} : Trace c d ws h x → (ws t).pc = .reply a →
      Trace c d (update ws t (ws t).resume) (h ++ [.ret t (ws t).seq a]) x

def Worker.due (w : Worker O A) : Nat :=
  w.todo.length + match w.pc with | .wait _ => 1 | _ => 0

def remaining (ws : Workers O A) := (ws false).due + (ws true).due

def Model.room (d : Model O A X) (n : Nat) (m : Memory) :=
  m.blocks.size + d.cost * n + d.finalCost ≤ 2^31

structure Resources (X : Type) where
  shared : GName → X → Memory → Assertion
  localOwn : GName → Bool → Int → Assertion
  frame : GName → Assertion

def Resources.both (r : Resources X) (γ : GName) (x : X) (ws : Workers O A) (m : Memory) :=
  iprop(heap γ m ∗ r.shared γ x m ∗ r.localOwn γ false (ws false).last ∗
    r.localOwn γ true (ws true).last ∗ r.frame γ)

/-- A call must run the deep embedding to its normal return on *all*
paths. The observation is checked in the returned memory. No frame of
the other worker, or of main, is available inside this obligation. -/
def Implements (p : Program) (c : Interface O A) (d : Model O A X) (r : Resources X) : Prop :=
  ∀ γ m x t op old, d.eligible op → m.blocks.size + d.cost ≤ 2^31 →
    let result := d.apply t op old x
    iprop(heap γ m ∗ r.shared γ x m ∗ r.localOwn γ t old ⊢ |==> (∃ v out,
      ⌜To p (c.enter t op m) (.live [] [v] out) ∧
        c.observe t op v out = some result.1 ∧ out.blocks.size ≤ m.blocks.size + d.cost⌝ ∗
      heap γ out ∗ r.shared γ result.2 out ∗ r.localOwn γ t result.1.2))

structure Verified (p : Program) (c : Source O A) (d : Model O A X) (r : Resources X)
    (Q : Log O A → Int → Prop) : Prop where
  entry : initial p = c.main
  eligible : ∀ t op, op ∈ c.scripts t → d.eligible op
  init : ∀ γ, iprop(world γ {} ⊢ |==> (∃ m,
    ⌜To p c.setup (.live [] [] m) ∧ d.room (remaining c.workers) m⌝ ∗
    r.both γ d.start c.workers m))
  method : Implements p c.toInterface d r
  post : ∀ γ ws h x m, Trace c d ws h x → (∀ t, (ws t).complete) →
    m.blocks.size + d.finalCost ≤ 2^31 →
    iprop(r.both γ x ws m ⊢ wp p (c.finish m) [] (results (Q h) (fun _ => False)))

end Theseus.Library.Concurrent
