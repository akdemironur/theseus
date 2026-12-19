import Theseus.Library.Mini.CounterAPI
import Theseus.Library.Mini.FailureIndex
import Theseus.Library.Mini.HistoryRules

/-! Catch the exception by value, then read the public destruction count.
The caller retains every original borrow, a single plan, and an arbitrary
unrelated frame. Every fresh block, including the copied exception, is
retired before the read. -/
namespace Theseus.Library.Mini.History
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {v : View} {pv : PlanView} {borrow : Append.SourceView}
  {γ : GName} {m : Memory} {s : Site} {q : State} {b : Budget} {i : Nat}
  {k : Code} {vs : Stack} {e : Expr} {id : String} {code n : Int}
  {w : Word} {Φ : Post} {R : Assertion} {l r j : Info}

def readCount (q : State) (l r j : Info) :=
  destructionCount (.var l q.plan.id) r j

theorem observe_failure (spec : Spec p v pv borrow) (counter : Counters p pv)
    (ready : Ready v pv s m q b) (op : Operand p borrow s m.enter q e (.reserve false n))
    (atIndex : FailureAt b i code) (position : i < q.size)
    (grow : q.cap < n) (allowed : n ≤ limit) (fit : b.destroyed+i ≤ 2147483647)
    (name : m.lookup q.plan.id = .ok (.loc q.plan.loc))
    (ordinary : Object.Ordinary k) (free : Free m k) (room : m.blocks.size+9*q.size+27 ≤ 2^31)
    (next : ∀ out c d xs,
      Ready v pv s out q c → Effect m out s q q d → d ≤ 9*q.size+27 →
      (∀ z, m.blocks.size ≤ z → z < out.blocks.size → out.blocks[z]? = some none) →
      c.destroyed = b.destroyed+i → xs.length = i → values xs = q.contents.take i →
      ((copyTemp m.blocks.size).entry :: releases xs).Nodup →
      Step m.blocks.size (.reserve false n) q b q c
        (fail code ((copyTemp m.blocks.size).entry :: releases xs)) →
      heap γ out ∗ usingPlan v pv γ s q c ∗ R ⊢
        wp p (.live (.jump .ret :: k) (.num (b.destroyed+i) :: vs) out)
          (w ++ ((copyTemp m.blocks.size).entry :: releases xs)) Φ) :
    heap γ m ∗ usingPlan v pv γ s q b ∗ R ⊢
      wp p (.live (.exec (command id e) ::
        .exec (.ret (some (readCount q l r j))) :: k) vs m) w Φ := by
  have phase : Object.Ordinary (.exec (.ret (some (readCount q l r j))) :: k) := fun _ _ => ordinary _ _
  refine command_rule spec ready op phase (fun a hi => free a hi) room ?_
  intro out u c reply d step effect bound active
  obtain ⟨restored,count,partialState,len,contents,rfl,distinct⟩ :=
    step.index atIndex position grow allowed fit
  subst u
  have gone (z : Nat) (lo : m.blocks.size ≤ z) (hi : z < out.blocks.size) :
      out.blocks[z]? = some none :=
    effect.added.holes z lo hi (fun hit =>
      Nat.not_le_of_lt (spec.bound ready.vector (.inl (.inr hit))) lo)
  have loc : out.lookup q.plan.id = .ok (.loc q.plan.loc) := by
    simpa only [Memory.lookup,effect.added.scopes] using name
  have final := next out c d partialState.items active effect bound gone count len contents distinct step
  dsimp only [fail]
  apply To.wp (t := .live (.eval (readCount q l r j) :: .jump .ret :: k) vs out) (Segment.one rfl rfl)
  unfold readCount
  unfold usingPlan at final ⊢
  iintro ⟨W,⟨V,B⟩,F⟩
  ihave %read := counter.read (γ := γ) (b := c) (i := r) (j := j) active.plan
    (Eval.var (i := l) loc) $$ [$W $B]
  rw [count] at read
  iapply (read (.jump .ret :: k) vs).wp final $$ [$W $V $B $F]

end Theseus.Library.Mini.History
