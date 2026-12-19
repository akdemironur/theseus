import Theseus.Applications.CircularProduct

/-! The two scalar registers are separately owned, checked and updated. -/
noncomputable section
namespace Theseus.Applications.Circular.Loops
open Logic Logic.Indexed Iris Iris.BI Framework Framework.Borrowed Framework.Dialogue Library Library.Ring
open Library.Ring.Client (var)
local bi (IProp CppGF)

open Library.Ring.Client (iterTest iterRead iterAdvance readAt compareEnd moveNext)

def bump (f : Scan) := increment (f.inc) (f.incArg) f.w
def term (f : Scan) := multiply f (f.factor) (f.star) (f.elem)
def body (f : Scan) := Stmt.block [
  accumulate f (f.dest) (f.factor) (f.star) (f.elem),bump f]

def pending (f : Scan) (k : Code) :=
  addCode f (f.dest) (.exec (bump f) :: .leave :: k)

def registers (γ : GName) (a b : Nat) (w z : Int) :=
  iprop(integer γ ⟨a,0⟩ 0 w ∗ integer γ ⟨b,0⟩ 0 z)

variable {f : Scan} {p : Program} {V : View} {I : IteratorView} {L : IteratorLifetime I} {m : Memory}
  {it : IteratorResult} {s : Ring.Site} {n j a b : Nat} {xs : List Int} {x w z : Int}
  {γ : GName} {k : Code} {hist : Logic.Word} {Φ : Post} {R : Assertion}

theorem openBody (f : Scan) :
    To p (.live (.exec (body f) :: k) [] m)
      (.live (.eval (term f) :: pending f k) [] m.enter) := by
  let rhs := term f
  let assign := Expr.binary ⟨.int,.lvalue,f.dest⟩ "+=" (var (f.dest) f.z .int) rhs
  refine Arguments.block.trans ?_
  exact To.step (u := .live (.eval assign :: .drop :: .exec (bump f) :: .leave :: k)
    [] m.enter) rfl rfl (Segment.one rfl rfl)

theorem storeTerm {mid : Memory} (f : Scan) (step : Changes m.enter mid 10 (fun _ => False))
    (weight : m.lookup f.w = .ok (.loc ⟨a,0⟩)) (result : m.lookup f.z = .ok (.loc ⟨b,0⟩))
    (rt : m.constantFloor = none) (sum : Fits (z+w*x)) (more : Fits (w+1))
    (next : ∀ out, Changes m out 10 (fun _ => True) →
      iprop(heap γ out ∗ registers γ a b (w+1) (z+w*x) ∗ R ⊢ wp p (.live k [] out) hist Φ)) :
    heap γ mid ∗ registers γ a b w z ∗ R ⊢
      wp p (.live (pending f k) [.num (w*x)] mid) hist Φ := by
  have lhs : mid.lookup f.z = .ok (.loc ⟨b,0⟩) := by
    simp only [Memory.lookup,step.scopes]
    exact result
  unfold registers at next ⊢
  iintro ⟨H,⟨W,Z⟩,R⟩
  ihave %fact := Indexed.agreement $$ [$H $Z]
  obtain ⟨dest,destSlot⟩ := fact
  let added := put mid ⟨b,0⟩ dest (.num (z+w*x))
  have rhs : added.lookup f.w = .ok (.loc ⟨a,0⟩) := by
    simp only [Memory.lookup,added,put,step.scopes]
    exact weight
  have assign : To p (.live (pending f k) [.num (w*x)] mid)
      (.live (.exec (bump f) :: .leave :: k) [] added) :=
    addFinish f (f.dest) lhs destSlot sum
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
    (inc (f.inc) (f.incArg) rhs srcSlot more _ _).trans (closeBody effect)
  have leave : heap γ updated ⊢ heap γ (restoreScope m updated) :=
    heap.transport (fun _ _ hb => hb) rt
  iapply close.wp wp_update
  imod Indexed.write (w := .num (w+1)) srcSlot trivial $$ [$H $W] with ⟨H,W⟩
  imodintro
  ihave H := leave $$ H
  iapply next _ (scopesRestored effect) $$ [$H $W $Z $R]

theorem accumulateTerm (api : IteratorOps p V I) (f : Scan)
    (live : V.live s n m) (held : L.held it m)
    (name : m.lookup f.it = .ok (.loc it.site.loc)) (valid : xs[j]? = some x)
    (weight : m.lookup f.w = .ok (.loc ⟨a,0⟩)) (result : m.lookup f.z = .ok (.loc ⟨b,0⟩))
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
  have run := product f (γ := γ) (vs := []) (hist := hist) (Φ := Φ)
    (R := iprop(integer γ ⟨a,0⟩ 0 w ∗ integer γ ⟨b,0⟩ 0 z ∗ R))
    api inner (L.live inside rt) name valid weight slot fit phase' room
    (f.factor) (f.star) (f.elem)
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

end Theseus.Applications.Circular.Loops
