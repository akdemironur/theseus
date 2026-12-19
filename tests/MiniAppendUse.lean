import Theseus.Library.Mini.AppendAPI

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library.Mini Iris

variable {v : Theseus.Library.Mini.View} {pv : PlanView} {γ : GName} {m : Memory}
  {s : Site} {q : Theseus.Library.Mini.State} {src : Item} {n : Nat} {b : Budget}
  {k : Code} {vs : Stack} {p : Program} {borrow : Append.SourceView}

-- A reference into the old prefix is a supported argument.
example (spec : Append.Spec p v pv borrow) (live : v.live s q m) (plan : pv.live q.plan m)
    (view : q.Borrow n src) (space : q.size < q.cap) (legal : b.Legal) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 8 ≤ 2^31)
    (safe : ∀ j, escapesCleanup (Library.Catch.object j) k = false) :
    Invocation γ p appendName [.ptr s.loc,.loc src.loc] m (usingPlan v pv γ s q b) k vs
      (Append.post v pv γ m s q src b) :=
  spec live plan (.inl ⟨n,view⟩) space legal ordinary room safe

example (view : q.Borrow n src) : (q.push (Append.nextItem m src)).Borrow n src :=
  view.push _

example : ¬ q.Borrow q.size src := by
  simp [State.Borrow,State.size]

example : Append.post v pv γ m s q src ⟨0,0,0⟩ =
    Append.fault v pv γ m s q ⟨0,0,0⟩ 2 71 := rfl

example : Append.post v pv γ m s q src ⟨1,0,0⟩ =
    Append.fault v pv γ m s q ⟨0,0,0⟩ 7 72 := rfl

example : Append.post v pv γ m s q src ⟨1,1,0⟩ =
    Append.appended v pv γ m s q src ⟨1,1,0⟩ := rfl

example : (Append.nextBudget ⟨1,1,0⟩).copies ≠ 1 := by decide
