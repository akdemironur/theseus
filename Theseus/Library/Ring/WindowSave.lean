import Theseus.Library.ReservedInt
import Theseus.Library.Ring.ClientLocals
import Theseus.Library.Ring.WindowGuards

/-! Bind the first returned value to its own automatic scalar.
The slot is reserved before the pop and activated by its normal
continuation, preserving the borrowed range throughout. -/
noncomputable section
namespace Theseus.Library.Ring.Client.Window
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def names (j : Nat) := [("d18",Addr.mk j 0),("d17",⟨2,0⟩),("d16",⟨1,0⟩)]
def scopes (j : Nat) : List Scope :=
  [{names := names j,owned := [j,2,1],exits := [("",.loc ⟨2,0⟩)]},{}]

structure Saved (n j : Nat) (m : Memory) : Prop where
  listing : m.scopes = scopes j
  first : Scalar j m
  covers : Covers n [j] m

variable {p : Program} {V : View} {A : Attachment} {n j cost : Nat} {W : Nat → Prop}
  {m out : Memory} {γ : GName} {x : Int} {xs : List Int}

theorem Saved.receiver (saved : Saved n j m) : m.lookup "d17" = .ok (.loc (fresh n).site.loc) := by
  simp only [Memory.lookup,saved.listing]
  rfl

theorem Saved.after (saved : Saved n j m) (step : Changes m out cost W) : Saved n j out :=
  ⟨step.scopes.trans saved.listing,saved.first.after step,saved.covers.after step⟩

theorem save (api : Operations p V) (recover : Recover V A)
    (ctx : Context n m) (held : A.held (fresh n) m) (live : V.live (fresh n).site n m)
    (room : m.blocks.size + 13 ≤ 2^31) (f : String) (tail : List Stmt)
    (hist : Logic.Word) (Φ : Post)
    (next : ∀ mid h, Saved n m.blocks.size mid → A.held (fresh n) mid →
      V.live (fresh n).site n mid → mid.blocks.size = m.blocks.size + 13 →
      iprop(heap γ mid ∗ V.own (fresh n).site n γ xs ∗
        owner γ 1 .auto .int n ∗ ownedInt γ m.blocks.size x ⊢
        wp p (.live (rest tail) [] mid) h Φ)) :
    heap γ m ∗ rights V γ n (x :: xs) ⊢
      wp p (.live (rest (store f :: tail)) [] m) hist Φ := by
  let s : Automatic.Site := ⟨"d18",m.blocks,(fresh n).scheduled,(fresh n).rest⟩
  have before : s.before = m := by
    change Memory.mk m.blocks ((fresh n).scheduled :: (fresh n).rest) = m
    rw [← ctx.scopes]
  have bound : 8 < m.blocks.size := A.bound held
  have nz : s.blocks.size ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (by decide) bound)
  have rt : s.waiting.constantFloor = none := rfl
  have prior : ∀ j, j < m.blocks.size → s.waiting.blocks[j]? = m.blocks[j]? :=
    s.installed_prior _
  have size : s.waiting.blocks.size = m.blocks.size + 1 := by
    simp [Automatic.Site.waiting,Automatic.Site.install,s]
  have active := V.extend live prior rt
  have reserved := (ctx.cover.add size prior)
  have attached := A.extend held prior
  have space := Automatic.Site.reserveInt (s := s) (by change m.blocks.size < 2^31; omega)
  rw [before] at space
  let info : Info := ⟨.int,.prvalue,loc f 13 15⟩
  let k := Instr.initLocal info ⟨"d18",.int,false⟩ s.addr :: rest tail
  have launch : To p (.live (rest (store f :: tail)) [] m)
      (.live (.eval (pop (loc f 13 15) "d17") :: k) [] s.waiting) :=
    Arguments.seq.trans (Arguments.declCall space)
  apply launch.wp
  have issue := Automatic.Site.issueReservation (γ := γ) nz rt
  rw [before] at issue
  have run := takeFirst (x := x) (xs := xs) (n := n) api (loc f 13 15) γ s.waiting k []
    active rfl (fun _ _ => ordinary tail _ _) (by omega) hist Φ
    iprop(owner γ 1 .auto .int n ∗ s.reservation γ)
  refine BIBase.Entails.trans ?_ wp_update
  unfold rights
  iintro ⟨H,B,O⟩
  imod issue $$ H with ⟨H,S⟩
  imodintro
  iapply run ?_ $$ [$H $B $O $S]
  intro mid ev live' step
  obtain ⟨final,init,frame,⟨cells,present⟩,grant⟩ :=
    Automatic.Site.initReserved (γ := γ) x nz rt step
  have other : ∀ i, i ≤ 8 → final.blocks[i]? = mid.blocks[i]? :=
    fun i le => frame.other i (Nat.ne_of_lt (Nat.lt_of_le_of_lt le bound))
  have runtime : final.constantFloor = none := by
    simpa only [Memory.constantFloor,frame.scopes] using step.runtime rt
  obtain ⟨held'',live''⟩ := keep recover (A.changed attached step) live' other runtime
  have context : Saved n m.blocks.size final := by
    refine ⟨frame.scopes.trans step.scopes,⟨bound,_,present,⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl⟩,?_⟩
    intro i b hb
    by_cases here : i = m.blocks.size
    · exact .inl (by simp [here])
    rw [frame.other i here] at hb
    exact reserved.after step i b hb
  have done : To p (.live k [.num x] mid) (.live (rest tail) [] final) := Arguments.initInt init
  apply done.wp
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨H,B,O,S⟩
  dsimp only [Automatic.Site.addr,s] at grant
  imod grant $$ [$H $S] with ⟨H,F,I⟩
  imodintro
  have consumed := step.size
  have last := next final (hist ++ ev) context held'' live'' (by rw [frame.size]; omega)
  unfold ownedInt at last
  iapply last $$ [$H $B $O $F $I]

end Theseus.Library.Ring.Client.Window
