import Theseus.Applications.CircularTemporary
import Theseus.Library.ReservedInt

/-! A caller may retain an integer returned by a method. Reservation
    precedes invocation, initialization follows it. -/
noncomputable section
namespace Theseus.Applications.Circular
open Logic Logic.Indexed Iris Iris.BI Framework Framework.Borrowed Framework.Dialogue Library Library.Ring
local bi (IProp CppGF)

variable {p : Program} {V : View} {A : Attachment} {I : IteratorView} {L : IteratorLifetime I}
  {u o t l q : String} {n j cost budget : Nat} {m out : Memory} {γ : GName}
  {xs ys : List Int} {x answer : Int} {ss : List Stmt} {W : Nat → Prop}

def store (t : String) (e : Expr) := Stmt.seq [.decl ⟨t,.int,false⟩ e]

theorem save {i : Info} {key : String} {args : List Expr}
    (recover : Recover V A) (ne : t ≠ o)
    (test : Read p (focus V A u o n) xs (.call i key args) (.num x) ys cost)
    (room : budget + 1 + cost ≤ 2^31)
    (next : Run p (focus V A u o n) ys (some ⟨t,budget,x⟩) (budget+1+cost) ss answer) :
    Run p (focus V A u o n) xs none budget (store t (.call i key args) :: ss) answer := by
  intro γ m hist ready ctx sizeStart
  change Base u o n m at ctx
  change Ready V A u o n m at ready
  have held := ready.held
  have live := ready.live
  change heap γ m ∗ V.own (fresh u o n).site n γ xs ∗ owner γ 1 .auto .int n ⊢ _
  let s : Automatic.Site := ⟨t,m.blocks,(fresh u o n).scheduled,(fresh u o n).rest⟩
  have before : s.before = m := by
    change Memory.mk m.blocks ((fresh u o n).scheduled :: (fresh u o n).rest) = m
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
  let e := Expr.call i key args
  let info := i
  let k := Instr.initLocal info ⟨t,.int,false⟩ s.addr :: code ss
  have launch : To p (.live (code (store t e :: ss)) [] m)
      (.live (.eval e :: k) [] s.waiting) :=
    Arguments.seq.trans (Arguments.declCall space)
  apply launch.wp
  have issue := Automatic.Site.issueReservation (γ := γ) nz rt
  rw [before] at issue
  have lookup : s.waiting.lookup o = .ok (.loc (fresh u o n).site.loc) := by
    simp [s, Automatic.Site.waiting, Automatic.Site.install,Memory.lookup,Fresh.scheduled,
      fresh,List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm ne)]
    rfl
  have run := test γ s.waiting k [] ⟨attached,active,lookup⟩
    (fun _ _ => ordinary ss _ _) (by omega) hist (post answer)
    iprop(owner γ 1 .auto .int n ∗ s.reservation γ)
  dsimp only [focus] at run
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨H,B,O⟩
  imod issue $$ H with ⟨H,S⟩
  imodintro
  iapply run ?_ $$ [$H $B $O $S]
  intro mid ev ready' step
  have live' := ready'.live
  obtain ⟨final,init,frame,⟨cells,present⟩,grant⟩ :=
    Automatic.Site.initReserved (γ := γ) x nz rt step
  have other : ∀ i, i ≤ 8 → final.blocks[i]? = mid.blocks[i]? :=
    fun i le => frame.other i (Nat.ne_of_lt (Nat.lt_of_le_of_lt le bound))
  have runtime : final.constantFloor = none := by
    simpa only [Memory.constantFloor,frame.scopes] using step.runtime rt
  obtain ⟨held'',live''⟩ := keep recover (A.changed attached step) live' other runtime
  have context : Saved u o t n m.blocks.size final := by
    refine ⟨frame.scopes.trans step.scopes,⟨bound,_,present,⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl⟩,?_⟩
    intro i b hb
    by_cases here : i = m.blocks.size
    · exact .inl (by simp [here])
    rw [frame.other i here] at hb
    exact reserved.after step i b hb
  have done : To p (.live k [.num x] mid) (.live (code ss) [] final) := Arguments.initInt init
  apply done.wp
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨H,B,O,S⟩
  dsimp only [Automatic.Site.addr,s] at grant
  imod grant $$ [$H $S] with ⟨H,F,I⟩
  imodintro
  have consumed := step.size
  subst budget
  have last := next γ final (hist ++ ev)
    ⟨held'',live'',by simpa only [Memory.lookup,frame.scopes] using ready'.name⟩
    context (by rw [frame.size]; omega)
  dsimp only [focus,Circular.frame,ownedInt] at last
  iapply last $$ [$H $B $O $F $I]

end Theseus.Applications.Circular
