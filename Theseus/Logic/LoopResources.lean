import Theseus.Logic.CountedSteps
import Theseus.Logic.Specs

/-! Iris resources at the head of bump_many. The caller's generation is
unchanged. The second key is a fresh by-value parameter local to this
invocation, retired on the way back to the caller. -/
noncomputable section
namespace Theseus.Logic
open Iris Iris.BI
local stepindex Nat
local bi (IProp CppGF)

/-- While rule for a variant-indexed machine invariant and a spatial
invariant. One induction step requires both a derivation of the body
against every successor and a corresponding frame-preserving update. -/
theorem wp_loop_head {p : Program} {test : Expr} {body inc : Stmt}
    {k : Code} {vs : Stack} {m : Memory} {n : Nat} {w : Word} {Φ : Post}
    (I : Nat → Memory → Prop) (P : Nat → Memory → Assertion)
    (zero : ∀ m, I 0 m → P 0 m ⊢ wp p (.live (loopTest test body inc ++ k) vs m) w Φ)
    (positive : ∀ r m, I (r+1) m →
      To p (.live (loopTest test body inc ++ k) vs m) (.live (loopBody test body inc ++ k) vs m))
    (preserve : ∀ r m, I (r+1) m →
      (∀ m', I r m' → P r m' ⊢ wp p (.live (loopTest test body inc ++ k) vs m') w Φ) →
      P (r+1) m ⊢ wp p (.live (loopBody test body inc ++ k) vs m) w Φ)
    (h : I n m) :
    P n m ⊢ wp p (.live (loopTest test body inc ++ k) vs m) w Φ := by
  induction n generalizing m with
  | zero => exact zero m h
  | succ r ih =>
    exact To.wp (positive r m h) (preserve r m h fun _ hm => ih hm)

/-- Entering and leaving an empty scope leaves the permission map intact. -/
theorem world_same {γ : GName} {m out : Memory} (blocks : out.blocks = m.blocks)
    (runtime : out.constantFloor = m.constantFloor) : world γ m ⊢ world γ out := by
  exact world.transport fun _ _ _ h => h.transport (by rw [blocks]) (runtime.trans h.runtime)

/-- The unary operation can require the singleton representation of a
scalar local. At the ABI name of a source function this is definitionally
the scalar proof mode's contract with equal return and post-state. -/
def CanonicalRefEffect (p : Program) (fn : String) (n z : Int) : Prop :=
  ∀ γ i k vs m a g, Canonical m a n →
    Call γ p i fn [0] (.loc a :: vs) m (point γ a g n) k vs
      (intPost γ a g z (fun out => ∃ b, HasInt m a b n ∧ out = putInt m a b z))

namespace ManyProof.Caller
variable {p : Program} {d : Source} (f : Caller d) (γ : GName) (R : Assertion) (I : Nat → Int)

def headMem (r : Nat) := f.atLoop (I r) r

def InvOwn (r : Nat) : Assertion := iprop(
  ⌜(r : Int) ≤ f.count⌝ ∗ point γ f.a f.b.generation (I r) ∗ point γ f.c 0 r)

theorem add_frame : Preserves f.m (f.atLoop f.n f.count) f.c := by
  intro j b n ne h
  refine ⟨h.nz,h.idx,?_,h.ty,h.size,h.live,h.scalar,h.cells,h.runtime⟩
  unfold atLoop
  rw [f.original]
  change (f.m.blocks.push _)[j]? = _
  change f.m.blocks.size ≠ j at ne
  rw [Array.getElem?_push, ite_eq_right (Ne.symm ne)]
  exact h.present

theorem drop_frame (z : Int) :
    Preserves (f.atLoop z 0) (manyOut f.m f.a f.b z) f.c := by
  intro j b n ne h
  refine ⟨h.nz,h.idx,?_,h.ty,h.size,h.live,h.scalar,h.cells,h.runtime⟩
  have eq : j ≠ (putInt f.m f.a f.b z).blocks.size := by
    rw [f.put_size]
    exact Ne.symm ne
  have hh := h.present
  simp only [atLoop, manyOut, Array.getElem?_push, ite_eq_right eq] at hh ⊢
  exact hh

theorem tombstone (z : Int) :
    (manyOut f.m f.a f.b z).blocks[f.c.block]? = some none := by
  simp only [manyOut, c, Array.getElem?_push, f.put_size, ↓reduceIte]

theorem add_local (start : I f.count.toNat = f.n) :
    world γ f.m ∗ point γ f.a f.b.generation f.n ∗ R ⊢
    |==> (world γ (f.headMem I f.count.toNat) ∗ f.InvOwn γ I f.count.toNat ∗ R) := by
  have fresh : f.m.blocks[f.c.block]? = none := by simp [c]
  simp only [headMem, InvOwn, Int.toNat_of_nonneg f.nonneg, start]
  iintro ⟨W,X,H⟩
  have alloc := fresh_point (γ := γ) (f.live_count f.n f.count) fresh f.add_frame
  rw [show (countBlock f.count).generation = 0 from rfl] at alloc
  imod alloc $$ W with ⟨W,C⟩
  imodintro
  iframe
  ipureintro
  exact Int.le_refl _

theorem drop_local :
    world γ (f.headMem I 0) ∗ f.InvOwn γ I 0 ∗ R ⊢
    |==> (world γ (manyOut f.m f.a f.b (I 0)) ∗
      point γ f.a f.b.generation (I 0) ∗ R) := by
  simp only [headMem, InvOwn, Int.natCast_zero]
  iintro ⟨W,⟨-,X,C⟩,H⟩
  imod end_point (f.tombstone _) (f.drop_frame _) $$ [$W $C] with W
  imodintro
  iframe

theorem write_count (z r : Int) :
    world γ (f.atLoop z r) ∗ point γ f.c 0 r ⊢
    |==> (world γ (f.atLoop z (r-1)) ∗ point γ f.c 0 (r-1)) := by
  have step := write_point (γ := γ) (f.live_count z r) (r-1)
  have update : putInt (f.atLoop z r) f.c (countBlock r) (r-1) = f.atLoop z (r-1) :=
    congrArg (fun (m : Memory) => {m with scopes := (f.atLoop z r).scopes}) (f.advance_count z r (r-1))
  rw [update] at step
  exact step

def nextCode (d : Source) (k : Code) : Code :=
  .drop :: .exec (.eval d.dec) :: .leave :: .again d.cmp d.body .skip :: k

private theorem untilCall (k : Code) (vs : Stack) (m : Memory)
    (name : m.enter.lookup d.xid = .ok (.loc f.a)) :
    To p (.live (loopBody d.cmp d.body .skip ++ k) vs m)
      (.live (.invoke (Source.info d.loc.call) d.callee [0] :: nextCode d k) (.loc f.a :: vs) m.enter) := by
  refine To.step (u := .live (.exec (.eval d.call) :: .exec (.eval d.dec) ::
    .leave :: .again d.cmp d.body .skip :: k) vs m.enter) rfl rfl ?_
  refine To.step (u := .live (.eval d.call :: nextCode d k) vs m.enter) rfl rfl ?_
  exact Arguments.call1.trans (Eval.var name _ _)

private theorem afterCall (k : Code) (vs : Stack) (z r : Int)
    (bounds : 0 < r ∧ r ≤ 2147483647) :
    To p (.live (nextCode d k) (.num z :: vs) (f.atLoop z r).enter)
      (.live (loopTest d.cmp d.body .skip ++ k) vs (f.atLoop z (r-1))) := by
  refine To.step (u := .live (.exec (.eval d.dec) :: .leave :: .again d.cmp d.body .skip :: k)
    vs (f.atLoop z r).enter) rfl rfl ?_
  refine (Exec.discard (f.decrease z r bounds) _ _).trans ?_
  refine (To.leave rfl).trans ?_
  refine To.step (u := .live (.exec .skip :: (loopTest d.cmp d.body .skip ++ k))
    vs (f.atLoop z (r-1))) rfl rfl ?_
  exact Exec.skip _ _

/-- Frame the private count and the entire caller continuation around an
abstract reference call. The call is checked at the invariant's current
value and must establish its next value. -/
theorem body_wp (k : Code) (vs : Stack) {w : Word} {Φ : Post}
    (r : Nat) (within : (↑(r+1) : Int) ≤ f.count)
    (op : CanonicalRefEffect p d.callee (I (r+1)) (I r))
    (rest : world γ (f.headMem I r) ∗ f.InvOwn γ I r ∗ R ⊢
      wp p (.live (loopTest d.cmp d.body .skip ++ k) vs (f.headMem I r)) w Φ) :
    world γ (f.headMem I (r+1)) ∗ f.InvOwn γ I (r+1) ∗ R ⊢
      wp p (.live (loopBody d.cmp d.body .skip ++ k) vs (f.headMem I (r+1))) w Φ := by
  let rem : Int := ↑(r+1)
  let z := I (r+1)
  let m := f.atLoop z rem
  have limit := f.bound
  have hx : HasInt m.enter f.a (f.cell z) z :=
    (f.live_x z rem).transport rfl f.has.runtime
  have call := call_frame (op γ (Source.info d.loc.call) (nextCode d k) vs m.enter f.a
    f.b.generation (hx.canonical rfl)) iprop(point γ f.c 0 rem ∗ R)
  apply To.wp (f.untilCall k vs m (f.lookup_x_inner z rem))
  refine BIBase.Entails.trans ?_ (Triple.use call ?_)
  · unfold InvOwn
    iintro ⟨W,⟨-,X,C⟩,H⟩
    ihave W := world_same (γ := γ) (m := f.headMem I (r+1)) (out := m.enter) rfl rfl $$ W
    iframe
  · intro e out v
    simp only [intPost]
    iintro ⟨W,⟨%post,X⟩,C,H⟩
    obtain ⟨rfl,⟨b,has,rfl⟩,rfl⟩ := post
    have eq := has.unique hx
    subst b
    have tail := f.afterCall (p := p) k vs (I r) rem (by omega)
    have hc' := show rem - 1 = (r : Int) by omega
    have wr := f.write_count γ (I r) rem
    simp only [resume, List.append_nil, m, f.advance_x]
    have resume : world γ (f.atLoop (I r) rem).enter ∗ point γ f.a f.b.generation (I r) ∗
        point γ f.c 0 rem ∗ R ⊢ wp p (.live (nextCode d k) (.num (I r) :: vs)
        (f.atLoop (I r) rem).enter) w Φ := by
      apply To.wp tail
      refine BIBase.Entails.trans ?_ wp_update
      iintro ⟨W,X,C,H⟩
      ihave W := world_same (γ := γ) (m := (f.atLoop (I r) rem).enter) (out := f.atLoop (I r) rem)
        rfl rfl $$ W
      imod wr $$ [$W $C] with ⟨W,C⟩
      imodintro
      rw [hc']
      unfold headMem at rest
      iapply rest
      unfold InvOwn
      iframe
      ipureintro
      omega
    iapply resume
    iframe

/-- The source variant is the private count. Its natural-number index
gives the lower bound and the proof maintains the upper bound. -/
theorem head_wp (k : Code) (vs : Stack) {w : Word} {Φ : Post}
    (step : ∀ r : Nat, (↑(r+1) : Int) ≤ f.count → CanonicalRefEffect p d.callee (I (r+1)) (I r))
    (rest : world γ (f.headMem I 0) ∗ f.InvOwn γ I 0 ∗ R ⊢
      wp p (.live k vs (f.headMem I 0)) w Φ)
    (r : Nat) (within : (r : Int) ≤ f.count) :
    world γ (f.headMem I r) ∗ f.InvOwn γ I r ∗ R ⊢
      wp p (.live (loopTest d.cmp d.body .skip ++ k) vs (f.headMem I r)) w Φ := by
  refine wp_loop_head (fun j m => (j : Int) ≤ f.count ∧ m = f.headMem I j)
    (fun j m => iprop(world γ m ∗ f.InvOwn γ I j ∗ R))
    ?_ ?_ ?_ ⟨within, rfl⟩
  · rintro m ⟨_,rfl⟩
    refine To.wp ?_ rest
    change To p (.live (.eval d.cmp :: .choose d.cmp.info (loopBody d.cmp d.body .skip) [] :: k)
      vs (f.atLoop (I 0) 0)) _
    exact (f.test _ _ _ _).trans (To.choose (b := false) rfl)
  · rintro j m ⟨_,rfl⟩
    change To p (.live (.eval d.cmp :: .choose d.cmp.info (loopBody d.cmp d.body .skip) [] :: k)
      vs (f.atLoop (I (j+1)) (↑(j+1)))) _
    refine (f.test _ _ _ _).trans ?_
    apply To.choose (b := true)
    simp [boolean, truth]
  · rintro j m ⟨hj,rfl⟩ ih
    exact f.body_wp γ R I k vs j hj (step j hj) (ih _ ⟨by omega,rfl⟩)

/-- The reference-call loop, including both parameter bindings,
the return expression and expiration of the private parameter. -/
theorem call_many (defn : d.Matches p) (start : I f.count.toNat = f.n)
    (step : ∀ r : Nat, (↑(r+1) : Int) ≤ f.count → CanonicalRefEffect p d.callee (I (r+1)) (I r))
    (i : Info) (order : List Nat) (args : Stack)
    (k : Code) (vs : Stack) (hd : gather order args = ([.loc f.a, .num f.count], vs))
    {w : Word} {Φ : Post}
    (rest : world γ (manyOut f.m f.a f.b (I 0)) ∗ point γ f.a f.b.generation (I 0) ∗ R ⊢
      wp p (.live k (.num (I 0) :: vs) (manyOut f.m f.a f.b (I 0))) w Φ) :
    world γ f.m ∗ point γ f.a f.b.generation f.n ∗ R ⊢
      wp p (.live (.invoke i d.fn order :: k) args f.m) w Φ := by
  have finish : world γ (f.headMem I 0) ∗ f.InvOwn γ I 0 ∗ R ⊢
      wp p (.live (d.after k) vs (f.headMem I 0)) w Φ :=
    To.wp (f.returnToCaller k vs (I 0))
      ((f.drop_local γ R I).trans ((bupd_mono rest).trans wp_update))
  have entry := f.enter k vs defn i order args hd
  have eq : f.headMem I f.count.toNat = f.atLoop f.n f.count := by
    simp [headMem, Int.toNat_of_nonneg f.nonneg, start]
  rw [← eq] at entry
  have openLoop : To p (.live (.exec d.loop :: d.after k) vs (f.headMem I f.count.toNat))
      (.live (loopTest d.cmp d.body .skip ++ d.after k) vs (f.headMem I f.count.toNat)) :=
    Segment.one rfl rfl
  have run := f.head_wp γ R I (d.after k) vs step finish f.count.toNat
    (by simp [Int.toNat_of_nonneg f.nonneg])
  exact To.wp (entry.trans openLoop)
    ((f.add_local γ R I start).trans ((bupd_mono run).trans wp_update))

end ManyProof.Caller

/-- A derived source rule for `while (count > 0) { op(x); --count; } return x;`.
The user supplies the referent value as a function of iterations remaining,
its initialization and exit equations, and a proof of the call at each
positive iteration. Both points-to assertions are threaded by the rule. -/
theorem counted_loop_canonical {p : Program} {d : ManyProof.Source} {n count z : Int}
    (defn : d.Matches p) (fits : Fits n) (nonneg : 0 ≤ count) (bound : count ≤ 2147483647)
    (I : Nat → Int) (start : I count.toNat = n) (finish : I 0 = z)
    (step : ∀ r : Nat, (↑(r+1) : Int) ≤ count → CanonicalRefEffect p d.callee (I (r+1)) (I r)) :
    CountEffect p d.fn n count z := by
  subst z
  intro γ i order args k vs m a g hd canon space
  apply Triple.inspect (agreement γ m a g n)
  rintro ⟨b,hx,rfl⟩
  let f : ManyProof.Caller d := ⟨m,a,b,n,count,hx,canon b hx,space,fits,nonneg,bound⟩
  intro w Φ
  refine f.call_many γ _ I defn start step i order args k vs hd ?_
  unfold cont
  iintro ⟨W,X,K⟩
  ispecialize K $$ %(.value (.num (I 0))) %(manyOut m a b (I 0)) %([] : Word) W
  simp only [List.append_nil, resume, f]
  iapply K
  unfold intPost
  iframe
  ipureintro
  exact ⟨rfl,⟨b,hx,rfl⟩,rfl⟩

/-- Retain the original source rule for callees accepting arbitrary scalar
representations. These contracts need no evidence about the sparse map. -/
theorem counted_loop {p : Program} {d : ManyProof.Source} {n count z : Int}
    (defn : d.Matches p) (fits : Fits n) (nonneg : 0 ≤ count) (bound : count ≤ 2147483647)
    (I : Nat → Int) (start : I count.toNat = n) (finish : I 0 = z)
    (step : ∀ r : Nat, (↑(r+1) : Int) ≤ count → RefEffect p d.callee (I (r+1)) (I r)) :
    CountEffect p d.fn n count z :=
  counted_loop_canonical defn fits nonneg bound I start finish
    (fun r h γ i k vs m a g _ => step r h γ i k vs m a g)

end Theseus.Logic
