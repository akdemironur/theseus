import Theseus.Library.Ring.WeightedFold

/-! The two accumulators are distinct live local objects and
initially hold 1 and 0. Their ownership survives the traversal. -/
noncomputable section
namespace Theseus.Library.Ring.Client.Weighted
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def names (a b : Nat) := [("d20",Addr.mk b 0),("d19",⟨a,0⟩),("d17",⟨2,0⟩),("d16",⟨1,0⟩)]
def scopes (a b : Nat) : List Scope :=
  [{names := names a b,owned := [b,a,2,1],exits := [("",.loc ⟨2,0⟩)]},{}]

structure Locals (n a b : Nat) (m : Memory) : Prop where
  listing : m.scopes = scopes a b
  weight : Scalar a m
  result : Scalar b m
  diff : a ≠ b
  covers : Covers n [b,a] m

def storage (γ : GName) (n a b : Nat) := iprop(
  owner γ 1 .auto .int n ∗ owner γ a .auto .int 1 ∗ owner γ b .auto .int 1)

variable {p : Program} {V : View} {A : Attachment} {m out : Memory} {n a b cost : Nat}
  {W : Nat → Prop} {γ : GName} {xs : List Int} {hist : Logic.Word} {Φ : Post}

theorem Locals.after (l : Locals n a b m) (step : Changes m out cost W) : Locals n a b out :=
  ⟨step.scopes.trans l.listing,l.weight.after step,l.result.after step,l.diff,l.covers.after step⟩

theorem Locals.ring (l : Locals n a b m) : m.lookup "d17" = .ok (.loc (fresh n).site.loc) := by
  simp only [Memory.lookup,l.listing]; rfl

theorem Locals.weightName (l : Locals n a b m) : m.lookup "d19" = .ok (.loc ⟨a,0⟩) := by
  simp only [Memory.lookup,l.listing]; rfl

theorem Locals.resultName (l : Locals n a b m) : m.lookup "d20" = .ok (.loc ⟨b,0⟩) := by
  simp only [Memory.lookup,l.listing]; rfl

theorem declare (f : String) (ctx : Context n m)
    (held : A.held (fresh n) m) (live : V.live (fresh n).site n m)
    (room : m.blocks.size + 2 ≤ 2^31)
    (next : ∀ a b out, Locals n a b out → A.held (fresh n) out → V.live (fresh n).site n out →
      out.blocks.size = m.blocks.size + 2 →
      iprop(heap γ out ∗ V.own (fresh n).site n γ xs ∗ registers γ a b 1 0 ∗ storage γ n a b ⊢
        wp p (.live (rest (compute f)) [] out) hist Φ)) :
    heap γ m ∗ rights V γ n xs ⊢ wp p (.live (rest (setup f)) [] m) hist Φ := by
  let s : Automatic.Site := ⟨"d19",m.blocks,(fresh n).scheduled,[{}]⟩
  let mid := s.install (s.liveInt 1)
  let sc := {(fresh n).scheduled with
    names := ("d19",s.addr) :: (fresh n).scheduled.names
    owned := s.blocks.size :: (fresh n).scheduled.owned}
  let t : Automatic.Site := ⟨"d20",mid.blocks,sc,[{}]⟩
  let out := t.install (t.liveInt 0)
  have first : s.before = m := by
    change Memory.mk m.blocks ((fresh n).scheduled :: (fresh n).rest) = m
    rw [← ctx.scopes]
  have lower : 8 < m.blocks.size := A.bound held
  have old : ∀ j, j < m.blocks.size → mid.blocks[j]? = m.blocks[j]? := s.installed_prior _
  have kept : ∀ j, j < mid.blocks.size → out.blocks[j]? = mid.blocks[j]? := t.installed_prior _
  have size : mid.blocks.size = m.blocks.size+1 := by simp [mid,Automatic.Site.install,s]
  have size' : out.blocks.size = mid.blocks.size+1 := by simp [out,Automatic.Site.install,t]
  have high : m.blocks.size < mid.blocks.size := by omega
  have prior : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]? :=
    fun j lt => (kept _ (Nat.lt_trans lt high)).trans (old _ lt)
  have context : Locals n m.blocks.size mid.blocks.size out := by
    refine ⟨rfl,⟨lower,s.liveInt 1,(kept _ high).trans (s.present _),?_,rfl⟩,
      ⟨by omega,t.liveInt 0,t.present _,?_,rfl⟩,Nat.ne_of_lt high,
      (ctx.cover.add size old).add size' kept⟩ <;> exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  have nz : s.blocks.size ≠ 0 := by change m.blocks.size ≠ 0; omega
  have nz' : t.blocks.size ≠ 0 := by change mid.blocks.size ≠ 0; omega
  have one := Automatic.Site.declareInt (p := p) (z := 1) (loc := loc f 7 16) nz
    (by change m.blocks.size < 2^31; omega) (by unfold Fits; omega)
  have zero := Automatic.Site.declareInt (p := p) (z := 0) (loc := loc f 8 16) nz'
    (by change mid.blocks.size < 2^31; omega) (by unfold Fits; omega)
  rw [first] at one
  have path : To p (.live (rest (setup f)) [] m) (.live (rest (compute f)) [] out) :=
    (one _ _).trans (zero _ _)
  have issue := Automatic.Site.intIssue (γ := γ) (z := 1) nz rfl
  have issue' := Automatic.Site.intIssue (γ := γ) (z := 0) nz' rfl
  rw [first] at issue
  change heap γ mid ⊢ |==> (heap γ out ∗ owner γ mid.blocks.size .auto .int 1 ∗
    slice γ ⟨mid.blocks.size,0⟩ 0 [0]) at issue'
  change heap γ m ⊢ |==> (heap γ mid ∗ owner γ m.blocks.size .auto .int 1 ∗
    slice γ ⟨m.blocks.size,0⟩ 0 [1]) at issue
  simp only [slice] at issue issue'
  have run := next _ _ out context (A.extend held prior) (V.extend live prior rfl) (by omega)
  unfold registers storage at run
  apply path.wp
  refine BIBase.Entails.trans ?_ wp_update
  unfold rights
  iintro ⟨H,B,O⟩
  imod issue $$ H with ⟨H,D,W,-⟩
  imod issue' $$ H with ⟨H,E,Z,-⟩
  imodintro
  iapply run $$ [$H $B $W $Z $O $D $E]

end Theseus.Library.Ring.Client.Weighted
