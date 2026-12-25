import Theseus.Library.Ring.Fold
import Theseus.Library.Ring.IteratorClient
import Theseus.Library.Ring.WeightedContext

/-! The multiply has two operand orders. One reads the weight
before borrowing the element. The other reads it after the loan
has been returned. The compound assignment follows both. -/
noncomputable section
namespace Theseus.Library.Ring.Client.Weighted
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

abbrev weightRead := Fold.weightRead "d19"
abbrev multiply := Fold.multiply "d19" "d21"
abbrev addCode := Fold.addCode "d20"

variable {p : Program} {V : View} {I : IteratorView} {m : Memory} {b : Block}
  {it : IteratorResult} {s : Site} {n j a : Nat} {xs : List Int} {x w y z : Int}
  {γ : GName} {k : Code} {vs : Stack} {hist : Logic.Word}
  {Φ : Post} {R : Assertion}

theorem addFinish (dest : String) (name : m.lookup "d20" = .ok (.loc ⟨a,0⟩))
    (slot : Slot m ⟨a,0⟩ b 0 .int .live (.num z)) (fits : Fits (z+y)) :
    To p (.live (addCode dest k) (.num y :: vs) m)
      (.live k vs (put m ⟨a,0⟩ b (.num (z+y)))) :=
  Fold.addFinish dest name slot fits

theorem product (api : IteratorOps p V I) (live : V.live s n m) (active : I.live it.site m)
    (name : m.lookup "d21" = .ok (.loc it.site.loc)) (valid : xs[j]? = some x)
    (weight : m.lookup "d19" = .ok (.loc ⟨a,0⟩))
    (slot : Slot m ⟨a,0⟩ b 0 .int .live (.num w)) (fit : Fits (w*x))
    (phase : Object.Ordinary k) (room : m.blocks.size + 10 ≤ 2^31)
    (pos op atVar : String)
    (next : ∀ out, Changes m out 10 (fun _ => False) →
      iprop(heap γ out ∗ V.own s n γ xs ∗ I.own it.site γ s.loc j ∗ R ⊢
        wp p (.live k (.num (w*x) :: vs) out) (hist ++ derefEvents m) Φ)) :
    heap γ m ∗ V.own s n γ xs ∗ I.own it.site γ s.loc j ∗ R ⊢
      wp p (.live (.eval (multiply pos op atVar) :: k) vs m) hist Φ :=
  Fold.product api live active name valid weight slot fit phase room pos op atVar next

/-! Symbolic traversal body with checked signed arithmetic. The
accumulator and weight tickets change separately. The iterator and
view are restored and no additional local survives the block. -/
def bump (f : String) := increment (loc f 11 5) (loc f 11 7) "d19"
def term (f : String) := multiply (loc f 10 15) (loc f 10 24) (loc f 10 25)
def body (f : String) := Stmt.block [
  accumulate (loc f 10 5) (loc f 10 15) (loc f 10 24) (loc f 10 25),bump f]

def pending (f : String) (k : Code) :=
  addCode (loc f 10 5) (.exec (bump f) :: .leave :: k)

def registers (γ : GName) (a b : Nat) (w z : Int) :=
  iprop(integer γ ⟨a,0⟩ 0 w ∗ integer γ ⟨b,0⟩ 0 z)

variable {p : Program} {V : View} {I : IteratorView} {L : IteratorLifetime I} {m : Memory}
  {it : IteratorResult} {s : Site} {n j a b : Nat} {xs : List Int} {x w z : Int}
  {γ : GName} {k : Code} {hist : Logic.Word} {Φ : Post} {R : Assertion}

theorem openBody (f : String) :
    To p (.live (.exec (body f) :: k) [] m)
      (.live (.eval (term f) :: pending f k) [] m.enter) := by
  let rhs := term f
  let assign := Expr.binary ⟨.int,.lvalue,loc f 10 5⟩ "+=" (var (loc f 10 5) "d20" .int) rhs
  refine Arguments.block.trans ?_
  exact To.step (u := .live (.eval assign :: .drop :: .exec (bump f) :: .leave :: k)
    [] m.enter) rfl rfl (Segment.one rfl rfl)

theorem storeTerm {mid : Memory} (f : String) (step : Changes m.enter mid 10 (fun _ => False))
    (weight : m.lookup "d19" = .ok (.loc ⟨a,0⟩)) (result : m.lookup "d20" = .ok (.loc ⟨b,0⟩))
    (rt : m.constantFloor = none) (sum : Fits (z+w*x)) (more : Fits (w+1))
    (next : ∀ out, Changes m out 10 (fun _ => True) →
      iprop(heap γ out ∗ registers γ a b (w+1) (z+w*x) ∗ R ⊢ wp p (.live k [] out) hist Φ)) :
    heap γ mid ∗ registers γ a b w z ∗ R ⊢
      wp p (.live (pending f k) [.num (w*x)] mid) hist Φ := by
  have lhs : mid.lookup "d20" = .ok (.loc ⟨b,0⟩) := by
    simp only [Memory.lookup,step.scopes]
    exact result
  unfold registers at next ⊢
  iintro ⟨H,⟨W,Z⟩,R⟩
  ihave %fact := Indexed.agreement $$ [$H $Z]
  obtain ⟨dest,destSlot⟩ := fact
  let added := put mid ⟨b,0⟩ dest (.num (z+w*x))
  have rhs : added.lookup "d19" = .ok (.loc ⟨a,0⟩) := by
    simp only [Memory.lookup,added,put,step.scopes]
    exact weight
  have assign : To p (.live (pending f k) [.num (w*x)] mid)
      (.live (.exec (bump f) :: .leave :: k) [] added) :=
    addFinish (loc f 10 5) lhs destSlot sum
  iapply assign.wp wp_update
  imod Indexed.write (w := .num (z+w*x)) destSlot trivial $$ [$H $Z] with ⟨H,Z⟩
  imodintro
  ihave %stored := Indexed.agreement $$ [$H $W]
  obtain ⟨src,srcSlot⟩ := stored
  let updated := put added ⟨a,0⟩ src (.num (w+1))
  have first := Changes.write (W := fun _ => True) destSlot (.num (z+w*x)) trivial
  have second := Changes.write (W := fun _ => True) srcSlot (.num (w+1)) trivial
  have effect : Changes m.enter updated 10 (fun _ => True) :=
    ((step.widen (fun _ _ => trivial)).trans first).trans second
  have close : To p (.live (.exec (bump f) :: .leave :: k) [] added)
      (.live k [] (restoreScope m updated)) :=
    (inc (loc f 11 5) (loc f 11 7) rhs srcSlot more _ _).trans (closeBody effect)
  have leave : heap γ updated ⊢ heap γ (restoreScope m updated) :=
    heap.transport (fun _ _ hb => hb) rt
  iapply close.wp wp_update
  imod Indexed.write (w := .num (w+1)) srcSlot trivial $$ [$H $W] with ⟨H,W⟩
  imodintro
  ihave H := leave $$ H
  iapply next _ (scopesRestored effect) $$ [$H $W $Z $R]

theorem accumulateTerm (api : IteratorOps p V I) (f : String)
    (live : V.live s n m) (held : L.held it m)
    (name : m.lookup "d21" = .ok (.loc it.site.loc)) (valid : xs[j]? = some x)
    (weight : m.lookup "d19" = .ok (.loc ⟨a,0⟩)) (result : m.lookup "d20" = .ok (.loc ⟨b,0⟩))
    (fit : Fits (w*x)) (sum : Fits (z+w*x)) (more : Fits (w+1))
    (phase : Object.Ordinary k) (room : m.blocks.size + 10 ≤ 2^31)
    (next : ∀ out, Changes m out 10 (fun _ => True) →
      iprop(heap γ out ∗ V.own s n γ xs ∗ I.own it.site γ s.loc j ∗
        registers γ a b (w+1) (z+w*x) ∗ R ⊢
        wp p (.live k [] out) (hist ++ derefEvents m.enter) Φ)) :
    heap γ m ∗ V.own s n γ xs ∗ I.own it.site γ s.loc j ∗ registers γ a b w z ∗ R ⊢
      wp p (.live (.exec (body f) :: k) [] m) hist Φ := by
  have rt := (V.range live).runtime
  have inner : V.live s n m.enter := V.extend live (fun _ _ => rfl) rt
  have inside : L.held it m.enter := L.extend held (fun _ _ => rfl)
  have phase' : Object.Ordinary (pending f k) := fun _ _ => phase _ _
  have lift : heap γ m ⊢ heap γ m.enter := heap.transport (fun _ _ h => h) rt
  apply (openBody f).wp
  unfold registers
  iintro ⟨H,B,T,⟨W,Z⟩,R⟩
  ihave H := lift $$ H
  ihave %fact := Indexed.agreement $$ [$H $W]
  obtain ⟨_,slot⟩ := fact
  have run := product (γ := γ) (vs := []) (hist := hist) (Φ := Φ)
    (R := iprop(integer γ ⟨a,0⟩ 0 w ∗ integer γ ⟨b,0⟩ 0 z ∗ R))
    api inner (L.live inside rt) name valid weight slot fit phase' room
    (loc f 10 15) (loc f 10 24) (loc f 10 25)
  unfold term
  iapply run ?_ $$ [$H $B $T $W $Z $R]
  intro mid step
  have assign := storeTerm (p := p) (γ := γ) (k := k) (hist := hist ++ derefEvents m.enter) (Φ := Φ)
    (R := iprop(V.own s n γ xs ∗ I.own it.site γ s.loc j ∗ R)) f step weight result rt sum more
  unfold registers at assign next
  iintro ⟨H,B,T,W,Z,R⟩
  iapply assign ?_ $$ [$H $W $Z $B $T $R]
  intro out effect
  iintro ⟨H,⟨W,Z⟩,B,T,R⟩
  iapply next out effect $$ [$H $B $T $W $Z $R]

end Theseus.Library.Ring.Client.Weighted
