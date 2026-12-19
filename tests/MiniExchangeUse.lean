import Theseus.Library.Mini.HistoryExchange

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Library.Mini
open Iris Iris.BI
local bi (IProp CppGF)

variable {v : Mini.View} {pv : PlanView} {p : Program} {borrow : Append.SourceView}
  {s t : Site} {m : Memory} {q r : Mini.State} {b : Budget} {k : Code} {vs : Stack}
  {w : Word} {Φ : Post} {R : Assertion} {γ : GName}

-- A live donor element is still readable from the destination even
-- after further growth attempts and clears on the moved-from vector.
example {xs ys : List History.Line} (pos : History.Position)
    (spec : History.Spec p v pv borrow) (share : Shared v pv) (move : Transfer.Assignment p v pv)
    (pair : History.Pair v pv m s q t r b) {x : Item} {j : Nat} (saved : r.Borrow j x)
    (dst : m.lookup s.id = .ok (.loc s.loc)) (src : m.lookup t.id = .ok (.loc t.loc))
    (valid : ∀ l ∈ xs, l.valid) (after : ∀ l ∈ ys, l.valid)
    (phase : Object.Ordinary k) (free : History.Free m k)
    (space : m.blocks.size + History.space q.size xs.length ys.length ≤ 2^31)
    (next : ∀ out z d rs ts (old : Mini.State), History.Pair v pv out t z s r d →
      Projection out x → (∀ i, x.owns i → out.blocks[i]? = m.blocks[i]?) →
      (∀ i, old.dynamic i → out.blocks[i]? = some none) →
      heap γ out ∗ Transfer.owners v pv γ t z s r d ∗ R ⊢
        wp p (.live k vs out) (w ++ History.events rs ++ releases old.items ++ History.events ts) Φ) :
    heap γ m ∗ Transfer.owners v pv γ s q t r b ∗ R ⊢
      wp p (.live (History.transaction s t pos (xs.map (History.Line.call s.id))
        (ys.map (History.Line.call t.id)) k) vs m) w Φ := by
  refine History.exchange pos spec share move pair dst src
    (History.script pair.active.vector dst valid)
    (fun _ _ name state => History.script state.vector name after) phase free
    (by simpa only [List.length_map] using space) ?_
  intro mid old c rs fresh out z d ts _ _ _ final preserved gone
  unfold Transfer.owners Transfer.pair at next ⊢
  iintro ⟨W,⟨⟨T,S⟩,P⟩,F⟩
  ihave %read := v.inspect final.other saved $$ [$W $S]
  iapply next out z d rs ts old final read
    (fun i owned => preserved i (.inr ⟨x,saved.mem,owned⟩)) gone $$ [$W $T $S $P $F]

-- A freshly inserted item on the moved-from side cannot have
-- reclaimed the saved donor identity.
example {x y : Item} {i j : Nat} (active : History.Pair v pv m t q s r b)
    (retained : r.Borrow i x) (new : q.Borrow j y) : y.loc ≠ x.loc := by
  intro eq
  have same : y.root = x.root := congrArg Addr.block eq
  exact active.apart x.root (.inr (.inr ⟨y,new.mem,by simp [Item.owns,same]⟩))
    (.inr (.inr ⟨x,retained.mem,by simp [Item.owns]⟩))
