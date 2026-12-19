import Theseus.Library.Mini.NoGrowth

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library.Mini
open Iris Iris.BI
local bi (IProp CppGF)

-- A client keeps a live borrow and its arbitrary frame across either
-- reserve method. The contents are inspected in the post-call store.
example {v : Library.Mini.View} {p : Program} {s : Site} {q : Library.Mini.State}
    {k : Code} {vs : Stack} {w : Word} {Φ : Post} {R : Assertion}
    {i : Nat} {x : Item} {m : Memory} {n : Int} {self arg : Expr} {γ : GName}
    (spec : NoGrowth p v) (move : Bool) (site : Info) (borrow : q.Borrow i x)
    (live : v.live s q m) (recv : Eval p self m (.ptr s.loc) m)
    (request : Eval p arg m (.num n) m) (fits : Fits n) (le : n ≤ q.cap)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 2 ≤ 2^31)
    (next : ∀ out, v.live s q out → Projection out x →
      heap γ out ∗ v.own γ s q ∗ R ⊢ wp p (.live k (.unit :: vs) out) w Φ) :
    heap γ m ∗ v.own γ s q ∗ R ⊢ wp p (.live
      (.eval (.call site (if move then reserveMoveName else reserveName) [self,arg]) :: k)
      vs m) w Φ := by
  apply (spec.apply move live recv request fits le ordinary room).use
  intro out valid _
  iintro ⟨H,V,F⟩
  ihave %access := v.inspect valid borrow $$ [$H $V]
  iapply next out valid access $$ [$H $V $F]
