import Theseus.Framework.Automatic.Composition
import Theseus.Applications.ChainCallerAction

/-! Factor the list's public constructor and action laws through one receiver.
Neither rule needs a list of the other live objects. -/
noncomputable section
namespace Theseus.Applications.Mixed.Chains
open Logic Logic.Indexed Library Library.IntList Framework.Automatic Lists Iris Iris.BI
local bi (IProp CppGF)

variable {V : View} {p : Program} {s : Site} {xs : List Node} {op : IntList.Action}
  {n : Nat} {x : Int} {i l : Info} {id arg pos : String} {e : Expr}

theorem declare (construct : Construct p V) (type : i.ty = ty) (space : n + 3 ≤ 2^31) :
    (table V).Introduction p n (.seq [.decl ⟨id,ty,false⟩ (.construct i ctorName [])])
      (instanceAt id n) 3 := by
  intro m sc rest γ k scopes size zero rt keep _
  subst n
  let f := Fresh.mk m.blocks id sc rest
  have before : f.before = m := by simp only [f,Fresh.before,← scopes]
  have rule := construct f γ i k [] (by rwa [before]) (by rwa [before]) type space
  rw [before] at rule
  refine Rule.consequence rule .rfl ?_
  intro exit out ev
  iintro ⟨%facts,H⟩
  obtain ⟨rfl,rfl,done,live⟩ := facts
  isplitl []
  · ipureintro
    refine ⟨rfl,rfl,?_,done.runtime,introduced live done.size done.other ?_⟩
    · have sc' := done.scopes
      simp only [f,Fresh.scheduled,Memory.schedule,Fresh.named,Fresh.site,Site.loc,keep,
        List.erase_cons_head] at sc'
      exact sc'
    intro j b ge alive
    have lt := (Array.getElem?_eq_some_iff.mp alive).choose
    have size : out.blocks.size = m.blocks.size + 3 := done.size
    have ne : j ≠ m.blocks.size+2 := by
      rintro rfl
      cases alive.symm.trans done.retired
    exact Binding.owns.mpr (.inl (show m.blocks.size ≤ j ∧ j ≤ m.blocks.size+1 from by omega))
  simp only [Table.bundle,table,instanceAt,f,Fresh.site]
  iframe

theorem act (plain : ∀ j, ¬op.extra j) (input : ∀ γ, op.input γ = iprop(emp))
    (invoke : ∀ {m : Memory} γ k vs, m.blocks.size = n → m.lookup id = .ok (.loc s.loc) →
      Object.Ordinary k → V.live m s xs →
      Rule γ p (.live (.eval e :: k) vs m) m iprop(V.own γ s xs ∗ op.input γ) k vs
        (IntList.post V γ m s xs op)) :
    (table V).Operation p id (.chain s xs) n e (op.result xs)
      (.chain s (updated op n xs)) (op.cost xs) := by
  intro m γ k vs live lookup size _ _ ordinary
  have rule := invoke γ k vs size lookup ordinary live
  rw [input] at rule
  refine Rule.consequence rule .rfl ?_
  intro exit out ev
  unfold IntList.post
  iintro ⟨%facts,H,-⟩
  obtain ⟨rfl,rfl,live,change⟩ := facts
  isplitl []
  · ipureintro
    exact ⟨rfl,rfl,change.scopes,V.runtime live,
      patch size change live (by simp) (fun j h => (plain j h).elim) (fun _ h => h)⟩
  simp only [Table.bundle,table]
  rw [← update size]
  iframe

theorem push (invoke : Invoke p V) (fit : Fits x) (space : n + 8 ≤ 2^31) :
    (table V).Operation p id (.chain s xs) n
      (.call i pushName [recv id pos l,.lit ⟨.int,.prvalue,arg⟩ x]) .unit
      (.chain s (⟨n+2,x⟩::xs)) 8 := by
  refine act (op := .push x) (fun _ h => h) (fun _ => rfl) ?_
  intro m γ k vs size lookup ordinary live
  have rule := invoke (.push x) γ m s xs k vs ordinary live fit (by rwa [size])
  refine rule.unary (Object.addressOf (Eval.var lookup) (V.address live)) ?_
  rw [← Indexed.Automatic.Site.literal_int arg fit]
  exact Eval.lit

theorem empty (invoke : Invoke p V) (space : n + 1 ≤ 2^31) :
    (table V).Operation p id (.chain s xs) n (.call i emptyName
      [.unary ⟨.ptr ty,.prvalue,pos⟩ "&" false
        (.cast ⟨ty,.lvalue,arg⟩ "NoOp" (.var l id))]) (boolean xs.isEmpty) (.chain s xs) 1 := by
  refine act (op := .empty) (fun _ h => h) (fun _ => rfl) ?_
  intro m γ k vs size lookup ordinary live
  have rule := invoke .empty γ m s xs k vs ordinary live trivial (by rwa [size])
  refine rule.nullary (Object.addressOf ?_ (V.address live))
  exact Eval.cast (Eval.var lookup) (by decide) rfl

end Theseus.Applications.Mixed.Chains
