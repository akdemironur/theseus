import Theseus.Library.Mini.FailureObserved

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Library.Mini
open Iris Iris.BI
local bi (IProp CppGF)

variable {v : Mini.View} {pv : PlanView} {p : Program} {borrow : Append.SourceView}
  {s : Site} {m : Memory} {q u : Mini.State} {b c : Budget} {k : Code} {vs : Stack}
  {w : Word} {Φ : Post} {R : Assertion} {γ : GName}
  {i base : Nat} {code n : Int} {e : Expr} {id : String} {l r j : Info}

-- For either failure, use the saved reference after the handler and
-- observe the exact destruction count and identities of retired items.
example {x : Item} {pos : Nat} (saved : q.Borrow pos x)
    (spec : History.Spec p v pv borrow) (counter : Counters p pv)
    (ready : History.Ready v pv s m q b)
    (op : History.Operand p borrow s m.enter q e (.reserve false n))
    (atIndex : History.FailureAt b i code) (position : i < q.size)
    (grow : q.cap < n) (allowed : n ≤ limit) (fit : b.destroyed+i ≤ 2147483647)
    (name : m.lookup q.plan.id = .ok (.loc q.plan.loc))
    (ordinary : Object.Ordinary k) (free : History.Free m k)
    (room : m.blocks.size+9*q.size+27 ≤ 2^31)
    (next : ∀ out c (xs : List Item), Projection out x → c.destroyed = b.destroyed+i →
      xs.length = i → values xs = q.contents.take i →
      ((History.copyTemp m.blocks.size).entry :: releases xs).Nodup →
      (∀ z, m.blocks.size ≤ z → z < out.blocks.size → out.blocks[z]? = some none) →
      heap γ out ∗ usingPlan v pv γ s q c ∗ R ⊢
        wp p (.live (.jump .ret :: k) (.num (b.destroyed+i) :: vs) out)
          (w ++ ((History.copyTemp m.blocks.size).entry :: releases xs)) Φ) :
    heap γ m ∗ usingPlan v pv γ s q b ∗ R ⊢
      wp p (.live (.exec (History.command id e) ::
        .exec (.ret (some (History.readCount q l r j))) :: k) vs m) w Φ := by
  refine History.observe_failure spec counter ready op atIndex position grow allowed fit name
    ordinary free room ?_
  intro out c d xs active _ _ gone count len contents unique _
  unfold usingPlan at next ⊢
  iintro ⟨W,⟨V,B⟩,F⟩
  ihave %proj := v.inspect active.vector saved $$ [$W $V]
  iapply next out c xs proj count len contents unique gone $$ [$W $V $B $F]

example : History.FailureAt ⟨-1,i,0⟩ i 72 := .copy (show (-1 : Int) < 0 by decide) rfl
example : History.FailureAt ⟨(i:Int)+1,-1,0⟩ i 71 := .allocation rfl (show (-1 : Int) < 0 by decide)

-- Counting the table as a successful element would shift the failure.
example : ¬History.FailureAt ⟨(i:Int)+1,-1,0⟩ (i+1) 71 := by
  intro h
  cases h with
  | allocation bad => simp at bad; omega

-- A copy failure cannot be reported as a storage failure.
example (atIndex : History.FailureAt b i 72) (position : i < q.size)
    (grow : q.cap < n) (allowed : n ≤ limit) (fit : b.destroyed+i ≤ 2147483647) :
    ¬History.Step base (.reserve false n) q b u c (History.fail 71 w) := by
  intro h
  obtain ⟨_,_,_,_,_,eq,_⟩ := h.index atIndex position grow allowed fit
  simp [History.fail] at eq
