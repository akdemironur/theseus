import Theseus.Library.Ring.Caller

/-! The client supplies the array and uses only the public constructor
rule. The initializer's lifetime event is retained in the history. -/
noncomputable section
namespace Theseus.Library.Ring.Client
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def post (answer : Int) := results (· = answer) (fun _ => False)

def rights (V : View) (γ : GName) (n : Nat) (xs : List Int) :=
  iprop(V.own (fresh n).site n γ xs ∗ owner γ 1 .auto .int n)

variable {p : Program} {V : View} {A : Attachment} {file : String} {n : Nat}
  {tail : List Stmt} {answer : Int}

theorem start (api : Spec p V A) (entry : Entry p file n tail) (pos : 0 < n) (size : n ≤ 2^30)
    (next : ∀ γ m, Context n m → A.held (fresh n) m → V.live (fresh n).site n m →
      m.blocks.size = 12 → iprop(heap γ m ∗ rights V γ n [] ⊢
        wp p (.live (rest tail) [] m) (fresh n).events (post answer))) :
    VerifiedMain p (· = answer) (fun _ => False) := by
  intro γ
  rw [entry]
  apply To.wp Arguments.block
  have nz : arraySite.blocks.size ≠ 0 := Nat.one_ne_zero
  have init := Automatic.Site.declareZeros (p := p) (loc := loc file 4 17)
    nz (by change 1 < 2^31; decide) (by omega) pos (rest (construct file n :: tail)) []
  apply init.wp
  have enter : heap γ {} ⊢ heap γ arraySite.before := heap.transport (fun _ _ h => h) rfl
  refine BIBase.Entails.trans (BIBase.Entails.trans of_scalar enter) ?_
  refine BIBase.Entails.trans ?_ wp_update
  have issue := Automatic.Site.zeroIssue (γ := γ) (n := n) nz rfl
  have run := api.construct (fresh n) γ (List.replicate n 0)
    ⟨.record ringName,.prvalue,loc file 5 26⟩ (base file n 34) (past file n) (rest tail) [] rfl
  rw [List.length_replicate] at run
  have rule := run (arguments pos size) range direct pos (by omega) (by change 2+10 ≤ 2^31; decide)
  have caller := rule [] (post answer) iprop(owner γ 1 .auto .int n) (fun e m ev => by
    iintro ⟨W,⟨%facts,Q⟩,O⟩
    obtain ⟨rfl,rfl,built,held,live⟩ := facts
    simp only [resume,List.nil_append]
    iapply next γ m (Context.built built) held live built.size
    unfold rights
    iframe)
  change heap γ arraySite.before ⊢ |==> wp p (.live (rest (construct file n :: tail)) []
    (values n)) [] (post answer)
  change heap γ (fresh n).before ∗ slice γ (fresh n).base (fresh n).gen (List.replicate n 0) ∗
    owner γ 1 .auto .int n ⊢ wp p (.live (rest (construct file n :: tail)) []
      (values n)) [] (post answer) at caller
  change heap γ arraySite.before ⊢ |==> (heap γ (fresh n).before ∗
    owner γ 1 .auto .int n ∗ slice γ (fresh n).base (fresh n).gen (List.replicate n 0)) at issue
  iintro W
  imod issue $$ W with ⟨W,O,X⟩
  imodintro
  iapply caller $$ [$W $X $O]

end Theseus.Library.Ring.Client
