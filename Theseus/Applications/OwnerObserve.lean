import Theseus.Applications.OwnerMethod

noncomputable section
namespace Theseus.Applications.Owning
open Logic Logic.Indexed Library Library.Unique Framework.Automatic Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {γ : GName} {m : Memory} {rest : List Scope}
  {xs ys zs : List Item} {n j : Nat} {s : Site} {h : Holding} {x : Int}
  {i l k u : Info} {id : String} {e : Expr} {v : Value}

theorem get (call : Get p V)
    (atReceiver : Focus id ⟨s,h⟩ ⟨s,h⟩ xs zs zs xs)
    (found : selected id s xs) (ty : i.ty = .ptr Unique.ty) (cast : l.ty = Unique.ty)
    (space : n + 1 ≤ 2^31) (value : ptr (targetOf h) = v) :
    Expression (interface V) p xs n
      (.call u getName [.unary i "&" false (.cast l "NoOp" (.var k id))]) v xs 1 := by
  subst v
  intro m rest γ code stack ok ordinary
  have current : V.valid m s h := valid ok atReceiver.before
  have recv := observe (p := p) (k := k) (lookup ok found) current.1 ty cast
  have invoke := call γ m s (targetOf h) code stack ordinary current.1 current.2 (by rwa [ok.size])
  have rule := invoke.nullary (i := u) recv
  refine Rule.consequence (rule.frame iprop(asset γ h ∗ V.items γ zs)) ?_ ?_
  · have before := arrange (γ := γ) V atReceiver.before
    rw [View.items,Unique.View.own] at before
    refine before.trans ?_
    iintro ⟨⟨H,A⟩,T⟩
    iframe
  intro exit out w
  have after := arrange (γ := γ) V atReceiver.after.symm
  rw [View.items,Unique.View.own] at after
  dsimp only [Unique.observed,result,interface]
  iintro ⟨⟨%facts,H⟩,A,T⟩
  obtain ⟨rfl,rfl,_,_,post⟩ := facts
  isplitl []
  · ipureintro
    exact ⟨rfl,rfl,stable ok post⟩
  iapply after
  iframe

theorem borrow (cut : Focus id ⟨s,some (j,x)⟩ ⟨s,some (j,x)⟩ xs zs zs xs)
    (ok : Frame (interface V) xs rest n m) :
    heap γ m ∗ (interface V).resources γ xs ⊢
      ⌜m.designate (.ptr ⟨j,0⟩) = .ok (.loc ⟨j,0⟩) ∧ m.load (.loc ⟨j,0⟩) = .ok (.num x)⌝ := by
  have active : Target m (some j) := (valid ok cut.before).2
  obtain ⟨b,a,plain⟩ := active
  have addr : m.designate (.ptr ⟨j,0⟩) = .ok (.loc ⟨j,0⟩) := by
    simp [Memory.designate,Memory.deref,Memory.element,Memory.storageAt,a.nz,a.present,a.extent,a.ty,
      plain.live,plain.elements,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have use := arrange (γ := γ) V cut.before
  rw [View.items] at use
  dsimp only [interface]
  iintro ⟨W,H⟩
  ihave ⟨R,-⟩ := use $$ H
  ihave ⟨-,A,-⟩ := V.borrow γ s j x $$ R
  ihave %actual := Indexed.agreement $$ [$W $A]
  obtain ⟨_,slot⟩ := actual
  ipureintro
  exact ⟨addr,slot.load (by intro h; cases h)⟩

theorem read {i' l' : Info} (call : Get p V)
    (cut : Focus id ⟨s,some (j,x)⟩ ⟨s,some (j,x)⟩ xs zs zs xs)
    (found : selected id s xs) (ty : i.ty = .ptr Unique.ty) (cast : l.ty = Unique.ty)
    (space : n + 1 ≤ 2^31) :
    Expression (interface V) p xs n
      (.cast i' "LValueToRValue" (.unary l' "*" false
        (.call u getName [.unary i "&" false (.cast l "NoOp" (.var k id))])))
      (.num x) xs 1 :=
  Expression.deref (get call cut found ty cast space rfl) (borrow cut)

end Theseus.Applications.Owning
