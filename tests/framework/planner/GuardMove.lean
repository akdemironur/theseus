import Program
import Theseus.Framework.SpatialPlan
import Theseus.Framework.Automatic.Mode
import Theseus.Applications.OwnerTransfer

/-! Borrow the receiver for get. The caller retains the sibling inventory
    and the resource needed to put the returned handle back with its asset. -/
noncomputable section
namespace GuardMove
open Theseus Library Library.Unique Applications.Owning Framework Framework.Automatic
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {γ : GName} {s : Site} {h : Holding}
  {i l k u : Info} {id : String} {xs zs : List Item} {n : Nat} {v : Value}

def separate (V : View) (γ : GName) (s : Site) (h : Holding) (q : Point) :=
  iprop(V.hold γ s q ∗ asset γ h)

theorem lend :
    V.own γ s h ⊢ V.hold γ s (targetOf h) ∗
      ∀ q, V.hold γ s q -∗ separate V γ s h q := by
  unfold Unique.View.own separate
  iintro ⟨H,A⟩
  iframe H
  iintro %q X
  iframe

set_option theseus.traceSpatial true in
theorem extract : Take iprop(V.own γ s h ∗ V.items γ zs) (V.hold γ s (targetOf h))
    iprop((∀ q, V.hold γ s q -∗ separate V γ s h q) ∗ V.items γ zs) := by
  fail_if_success cpp_reserve
  cpp_reserve [@lend]

set_option theseus.traceSpatial true in
theorem restore :
    V.hold γ s (targetOf h) ∗ (∀ q, V.hold γ s q -∗ separate V γ s h q) ∗ V.items γ zs ⊢
      separate V γ s h (targetOf h) ∗ V.items γ zs := by
  cpp_reserve

structure Route (V : View) : Prop where
  acquire : ∀ {γ s h zs}, Take iprop(V.own γ s h ∗ V.items γ zs) (V.hold γ s (targetOf h))
    iprop((∀ q, V.hold γ s q -∗ separate V γ s h q) ∗ V.items γ zs)
  close : ∀ {γ s h zs},
    V.hold γ s (targetOf h) ∗ (∀ q, V.hold γ s q -∗ separate V γ s h q) ∗ V.items γ zs ⊢
      separate V γ s h (targetOf h) ∗ V.items γ zs

theorem observeGet (call : Get p V) (route : Route V)
    (atReceiver : Focus id ⟨s,h⟩ ⟨s,h⟩ xs zs zs xs)
    (found : selected id s xs) (ty : i.ty = .ptr Unique.ty) (cast : l.ty = Unique.ty)
    (space : n + 1 ≤ 2^31) (value : ptr (targetOf h) = v) :
    Automatic.Expression (interface V) p xs n
      (.call u getName [.unary i "&" false (.cast l "NoOp" (.var k id))]) v xs 1 := by
  subst v
  intro m rest γ code stack ok ordinary
  have current : V.valid m s h := valid ok atReceiver.before
  have recv := observe (p := p) (k := k) (lookup ok found) current.1 ty cast
  have invoke := call γ m s (targetOf h) code stack ordinary current.1 current.2 (by rwa [ok.size])
  have before := arrange (γ := γ) V atReceiver.before
  have after := arrange (γ := γ) V atReceiver.after.symm
  rw [View.items] at before after
  refine Take.rule (invoke.nullary (i := u) recv) (Take.before before route.acquire) ?_
  intro exit out w
  dsimp only [Unique.observed,result,interface]
  iintro ⟨⟨%facts,H⟩,F⟩
  obtain ⟨rfl,rfl,_,_,post⟩ := facts
  isplitl []
  · ipureintro
    exact ⟨rfl,rfl,stable ok post⟩
  have back : iprop(V.hold γ s (targetOf h) ∗
      (∀ q, V.hold γ s q -∗ separate V γ s h q) ∗ V.items γ zs ⊢ V.items γ xs) :=
    BIBase.Entails.trans (route.close (h := h)) after
  iapply back $$ [$H $F]

section
@[local cpp_ledger] def provider (spec : Spec p V) : Provider p Item :=
  ⟨interface V, List.length, cleanup spec.destroy⟩

attribute [local cpp_operation] Applications.Owning.fresh Applications.Owning.move observeGet

theorem routed (route : Route V) (owners : Spec Campaign.program V) : Complete Campaign.program 27 := by
  cpp_client
  all_goals exact route
end

theorem client (owners : Spec Campaign.program V) : Complete Campaign.program 27 :=
  routed ⟨extract,restore⟩ owners

theorem noChargedSkip {stop : Bool} {f : Expr} {d : Nat}
    (skipped : Right (interface V) p xs n stop f stop v zs d) :
    d = 0 ∧ zs = xs ∧ v = boolean stop := by
  cases stop <;> cases skipped <;> exact ⟨rfl,rfl,rfl⟩

#print axioms lend
#print axioms extract
#print axioms restore
#print axioms observeGet
#print axioms routed
#print axioms client
#print axioms noChargedSkip
end GuardMove
