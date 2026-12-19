import Theseus.Applications.CircularFold

/-! Two distinct live registers, starting at arbitrary representable values. -/
noncomputable section
namespace Theseus.Applications.Circular.Loops
open Logic Logic.Indexed Iris Iris.BI Framework Framework.Borrowed Framework.Dialogue Library Library.Ring
local bi (IProp CppGF)

open Library.Ring.Client (iterTest iterRead iterAdvance readAt compareEnd moveNext)

def names (u o wId zId : String) (a b : Nat) := [(zId,Addr.mk b 0),(wId,⟨a,0⟩),(o,⟨2,0⟩),(u,⟨1,0⟩)]
def scopes (u o wId zId : String) (a b : Nat) : List Scope :=
  [{names := names u o wId zId a b,owned := [b,a,2,1],exits := [("",.loc ⟨2,0⟩)]},{}]

structure Locals (u o wId zId : String) (n a b : Nat) (m : Memory) : Prop where
  listing : m.scopes = scopes u o wId zId a b
  first : o ≠ wId
  second : o ≠ zId
  apart : wId ≠ zId
  weight : Scalar a m
  result : Scalar b m
  diff : a ≠ b
  covers : Covers u o n [b,a] m

def storage (γ : GName) (n a b : Nat) := iprop(
  owner γ 1 .auto .int n ∗ owner γ a .auto .int 1 ∗ owner γ b .auto .int 1)

variable {u o wId zId : String} {p : Program} {V : View} {A : Attachment} {m out : Memory} {n a b cost : Nat}
  {W : Nat → Prop} {γ : GName} {xs : List Int} {hist : Logic.Word} {Φ : Post}

theorem Locals.after (l : Locals u o wId zId n a b m) (step : Changes m out cost W) : Locals u o wId zId n a b out :=
  ⟨step.scopes.trans l.listing,l.first,l.second,l.apart,l.weight.after step,l.result.after step,l.diff,l.covers.after step⟩

theorem Locals.ring (l : Locals u o wId zId n a b m) : m.lookup o = .ok (.loc (fresh u o n).site.loc) := by
  simp [Memory.lookup,l.listing,scopes,names,List.lookup,beq_eq_false_iff_ne.mpr l.first,
    beq_eq_false_iff_ne.mpr l.second]; rfl

theorem Locals.weightName (l : Locals u o wId zId n a b m) : m.lookup wId = .ok (.loc ⟨a,0⟩) := by
  simp [Memory.lookup,l.listing,scopes,names,List.lookup,beq_eq_false_iff_ne.mpr l.apart]; rfl

theorem Locals.resultName (l : Locals u o wId zId n a b m) : m.lookup zId = .ok (.loc ⟨b,0⟩) := by
  simp [Memory.lookup,l.listing,scopes,names,List.lookup]; rfl

def WithPair (p : Program) (V : View) (A : Attachment) (u o wId zId : String)
    (n : Nat) (xs : List Int) (w z : Int) (budget : Nat) (ss : List Stmt) (answer : Int) :=
  ∀ γ m hist a b, Locals u o wId zId n a b m → A.held (fresh u o n) m →
    V.live (fresh u o n).site n m → m.blocks.size = budget →
    iprop(heap γ m ∗ V.own (fresh u o n).site n γ xs ∗ registers γ a b w z ∗ storage γ n a b ⊢
      wp p (.live (code ss) [] m) hist (post answer))

theorem declare {w z answer : Int} {budget : Nat} {ss : List Stmt} {wInit zInit : String}
    (nw : o ≠ wId) (nz : o ≠ zId) (apart : wId ≠ zId)
    (weight : Fits w) (total : Fits z) (room : budget + 2 ≤ 2^31)
    (next : WithPair p V A u o wId zId n xs w z (budget+2) ss answer) :
    Run p (focus V A u o n) xs none budget
      (Automatic.Site.localInt wId wInit w :: Automatic.Site.localInt zId zInit z :: ss) answer := by
  intro γ m hist ready ctx sz
  change Base u o n m at ctx
  have held := ready.held
  have live := ready.live
  subst budget
  change heap γ m ∗ rights u o V γ n xs ⊢ _
  let s : Automatic.Site := ⟨wId,m.blocks,(fresh u o n).scheduled,[{}]⟩
  let mid := s.install (s.liveInt w)
  let sc := {(fresh u o n).scheduled with
    names := (wId,s.addr) :: (fresh u o n).scheduled.names
    owned := s.blocks.size :: (fresh u o n).scheduled.owned}
  let t : Automatic.Site := ⟨zId,mid.blocks,sc,[{}]⟩
  let out := t.install (t.liveInt z)
  have first : s.before = m := by
    change Memory.mk m.blocks ((fresh u o n).scheduled :: (fresh u o n).rest) = m
    rw [← ctx.scopes]
  have lower : 8 < m.blocks.size := A.bound held
  have old : ∀ j, j < m.blocks.size → mid.blocks[j]? = m.blocks[j]? := s.installed_prior _
  have kept : ∀ j, j < mid.blocks.size → out.blocks[j]? = mid.blocks[j]? := t.installed_prior _
  have size : mid.blocks.size = m.blocks.size+1 := by simp [mid,Automatic.Site.install,s]
  have size' : out.blocks.size = mid.blocks.size+1 := by simp [out,Automatic.Site.install,t]
  have high : m.blocks.size < mid.blocks.size := by omega
  have prior : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]? :=
    fun j lt => (kept _ (Nat.lt_trans lt high)).trans (old _ lt)
  have context : Locals u o wId zId n m.blocks.size mid.blocks.size out := by
    refine ⟨rfl,nw,nz,apart,⟨lower,s.liveInt w,(kept _ high).trans (s.present _),?_,rfl⟩,
      ⟨by omega,t.liveInt z,t.present _,?_,rfl⟩,Nat.ne_of_lt high,
      (ctx.cover.add size old).add size' kept⟩ <;> exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  have nz : s.blocks.size ≠ 0 := by change m.blocks.size ≠ 0; omega
  have nz' : t.blocks.size ≠ 0 := by change mid.blocks.size ≠ 0; omega
  have one := Automatic.Site.declareInt (p := p) (z := w) (loc := wInit) nz
    (by change m.blocks.size < 2^31; omega) weight
  have zero := Automatic.Site.declareInt (p := p) (z := z) (loc := zInit) nz'
    (by change mid.blocks.size < 2^31; omega) total
  rw [first] at one
  have path : To p (.live (code (Automatic.Site.localInt wId wInit w :: Automatic.Site.localInt zId zInit z :: ss)) [] m) (.live (code ss) [] out) :=
    (one _ _).trans (zero _ _)
  have issue := Automatic.Site.intIssue (γ := γ) (z := w) nz rfl
  have issue' := Automatic.Site.intIssue (γ := γ) (z := z) nz' rfl
  rw [first] at issue
  change heap γ mid ⊢ |==> (heap γ out ∗ owner γ mid.blocks.size .auto .int 1 ∗
    slice γ ⟨mid.blocks.size,0⟩ 0 [z]) at issue'
  change heap γ m ⊢ |==> (heap γ mid ∗ owner γ m.blocks.size .auto .int 1 ∗
    slice γ ⟨m.blocks.size,0⟩ 0 [w]) at issue
  simp only [slice] at issue issue'
  have run := next γ out hist _ _ context (A.extend held prior) (V.extend live prior rfl) (by omega)
  unfold registers storage at run
  apply path.wp
  refine BIBase.Entails.trans ?_ wp_update
  unfold rights
  iintro ⟨H,B,O⟩
  imod issue $$ H with ⟨H,D,W,-⟩
  imod issue' $$ H with ⟨H,E,Z,-⟩
  imodintro
  iapply run $$ [$H $B $W $Z $O $D $E]

end Theseus.Applications.Circular.Loops
