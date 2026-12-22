import Theseus.Framework.Automatic.Inside
import Theseus.Applications.OwnerObserve
import Theseus.Framework.Spatial

/-! Get in an empty branch scope. The account for the extra block comes
    from the public method contract. No implementation or client is imported. -/
noncomputable section
namespace Theseus.Applications.Owning
open Logic Logic.Indexed Library Library.Unique Framework Framework.Automatic Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {m actual : Memory} {xs zs : List Item} {rest : List Scope}
  {n cost j : Nat} {s : Site} {h : Holding} {x : Int} {u i l k : Info} {id : String}

/-- Strip just the empty scope from the post-store. All block facts
    including the method's spent receiver slot describe these same blocks. -/
theorem nestedStable (ok : Frame (interface V) xs rest n m)
    (post : Unique.Post m.enter actual cost (fun _ => False) none) :
    ∃ out : Memory, actual = out.enter ∧ Frame (interface V) xs rest (n+cost) out := by
  let out : Memory := ⟨actual.blocks,m.scopes⟩
  have same : actual = out.enter := by
    have sc := post.scopes
    cases actual
    exact congrArg (Memory.mk _) sc
  exact ⟨out,same,stable ok ⟨rfl,post.size,post.other,post.retired,post.freed,post.changed⟩⟩

theorem getInside (method : Get p V)
    (cut : Focus id ⟨s,h⟩ ⟨s,h⟩ xs zs zs xs)
    (found : selected id s xs) (ty : i.ty = .ptr Unique.ty) (cast : l.ty = Unique.ty)
    (space : n+1 ≤ 2^31)
    (route : ∀ γ, Take iprop((V.hold γ s (targetOf h) ∗ asset γ h) ∗ V.items γ zs)
      (V.hold γ s (targetOf h)) iprop(V.items γ zs ∗ asset γ h)) :
    Inside (interface V) p xs n
      (.call u getName [.unary i "&" false (.cast l "NoOp" (.var k id))])
      (ptr (targetOf h)) xs 1 := by
  intro m rest γ code stack ok ordinary
  have validAt : V.valid m.enter s h := V.keep (valid ok cut.before) (fun _ _ => rfl)
  have loc : m.enter.lookup id = .ok (.loc s.loc) := lookup (m := m) ok found
  have self := observe (p := p) (k := k) loc validAt.1 ty cast
  have read := method γ m.enter s (targetOf h) code stack ordinary validAt.1 validAt.2
    (by change m.blocks.size + 1 ≤ _; rwa [ok.size])
  have before := arrange (γ := γ) V cut.before
  have after := arrange (γ := γ) V cut.after.symm
  rw [View.items,Unique.View.own] at before after
  refine Take.rule (read.nullary (i := u) self) (Take.before before (route γ)) ?_
  intro exit out word
  dsimp only [Unique.observed,insideResult,interface]
  iintro ⟨⟨%facts,H⟩,F,A⟩
  obtain ⟨rfl,rfl,_,_,post⟩ := facts
  isplitl []
  · ipureintro
    exact ⟨rfl,rfl,nestedStable ok post⟩
  iapply after
  iframe

end Theseus.Applications.Owning
