import Proof

/-! A client of the actual selected method. Spell out the resources on
both sides of the transfer. App.result by itself cannot supply this type. -/
noncomputable section
namespace ReleaseClient
open Theseus Logic Logic.Indexed Library Iris Iris.BI App
local bi (IProp CppGF)

def rights (γ : GName) : Holding → Assertion
  | none => iprop(emp)
  | some (j,x) => iprop(owner γ j (.dynamic false) .int 1 ∗ cell γ ⟨j,0⟩ 0 .int .live x.stored)

example : symbol = Unique.releaseName := rfl
example (γ : GName) : asset γ none = iprop(emp) := rfl
example (γ : GName) (j : Nat) (x : Int) :
    asset γ (some (j,.initialized x)) = Unique.asset γ (some (j,x)) := rfl
example (γ : GName) (j : Nat) : asset γ (some (j,.uninitialized)) =
    iprop(owner γ j (.dynamic false) .int 1 ∗ cell γ ⟨j,0⟩ 0 .int .live .uninit) := rfl

theorem transfer {a ptr : Addr} {q : Holding} {m : Memory}
    (h : ready a ptr q m) (i : Info) (k : Code) (order : List Nat) (args rest : Stack)
    (argsAtCall : gather order args = ([.ptr a], rest))
    (phase : dispatchPhase m (.loc a) k = .loc a) :
    ∃ c : Block, m.blocks[ptr.block]? = some (some c) ∧
    ∃ v out, released q ptr m v out ∧
      Behavior.MustReach program (.live (.invoke i symbol order :: k) args m)
        (.live k (v :: rest) out) (fun x y => RollbackTrace.observe x y = []) ∧
      iprop(⊢ |==> ∃ γ, heap γ m ∗
        (cell γ ptr c.generation (.ptr .int) .live (.ptr (oldPointer q)) ∗ rights γ q)) ∧
      ∀ γ F, iprop(heap γ m ∗
        (cell γ ptr c.generation (.ptr .int) .live (.ptr (oldPointer q)) ∗ rights γ q) ∗ F ⊢
        |==> (heap γ out ∗ ⌜released q ptr m v out⌝ ∗
          cell γ ptr c.generation (.ptr .int) .live (.ptr .null) ∗ rights γ q ∗ F)) := by
  obtain ⟨c,hc,v,out,handoff⟩ := App.release h i k order args rest argsAtCall phase
  exact ⟨c,hc,v,out,handoff.sound.1,handoff.sound.2,handoff.init,handoff.transfer⟩

-- The witness for new int is the actual uninitialized scalar block.
-- A read here would be undefined. release is nevertheless callable twice.
example : Witness.allocation .uninitialized = Dynamic.uninit false 1 := rfl
example : (Witness.caller (some .uninitialized)).load (.loc ⟨3,0⟩) =
    .error (.ub "read of indeterminate value") := rfl
example (x : Option Contents) :
    ∃ mid out, Witness.call (Witness.caller x) mid (oldPointer (Witness.holding x)) ∧
      Witness.call mid out .null ∧ out.blocks[3]? = (Witness.caller x).blocks[3]? ∧
      out.blocks[5]? = (Witness.caller x).blocks[5]? := Witness.twice x

variable {γ : GName} {j : Nat} {x y : Contents} {m : Memory}

-- A loan may write the cell before returning it. The owner keeps the ticket.
example : asset γ (some (j,x)) ⊢ cell γ ⟨j,0⟩ 0 .int .live x.stored ∗
    ∀ z : Int, integer γ ⟨j,0⟩ 0 z -∗ asset γ (some (j,.initialized z)) := by
  simp only [asset,Contents.stored,integer]
  iintro ⟨O,X⟩
  iframe X
  iintro %z Y
  iframe

example {ptr : Addr} {c : Block} {g : Nat} (h : pointee (some (j,x)) m)
    (s : Slot m ptr c g (.ptr .int) .live (.ptr ⟨j,0⟩)) :
    ¬ ∀ name, iprop(heap name m ∗ cell name ⟨j,0⟩ 0 .int .live x.stored ⊢
       |==> heap name (Dynamic.released m j)) := cannotFreeBorrow h s

-- Full returned rights suffice to delete either kind of int exactly once.
example {e : Expr} {i : Info} (eval : Eval program e m (.ptr ⟨j,0⟩) m)
    (plain : Dynamic.Simple m j) :
    Expression γ program (.deleteObj i false e) m (asset γ (some (j,x))) (Dynamic.freed m j) := by
  intro k vs
  refine Rule.consequence (Dynamic.delete_region_rule (g := 0) (slots := [x.stored])
    eval plain (fun _ => rfl) k vs) ?_ ?_
  · simp only [asset,region,List.length_cons,List.length_nil]
    iintro ⟨O,X⟩; iframe
  · intro _ _ _; iintro H; iexact H

example : rights γ (some (j,x)) ∗ rights γ (some (j,y)) ⊢ False := cannotDuplicate γ y
example (h : pointee (some (j,x)) m) :
    heap γ (Dynamic.released m j) ∗ rights γ (some (j,x)) ⊢ False := cannotReuse γ h

end ReleaseClient
