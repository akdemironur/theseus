import Theseus.Framework.BorrowedMode
import Theseus.Library.Queue.Contract

/-! Public translation of the borrowed-buffer protocol. No body theorem,
layout module, source locations or program declarations are needed. -/
noncomputable section
namespace Theseus.Applications.Bounded
open Logic Logic.Indexed Library Library.Queue Framework.Borrowed Iris Iris.BI
local bi (IProp CppGF)

def place (r : Instance) : Site := ⟨r.id,r.root,atSlot r.base⟩

def storageView (V : Queue.View) : Family (List Int) where
  cls := cls
  ctor := ctorName
  width := 4
  cost := 8
  init _ := []
  live r := V.live (place r) r.size
  own r := V.own (place r) 0 r.size
  address h := V.address h
  active h := V.active h
  bound h := V.bound h
  preserve h keep rt := V.preserve h keep rt

def putValue : ValueMethod (List Int) :=
  ⟨pushName,2,pushes,fun n xs _ => boolean (decide (xs.length < n))⟩

def getValue : RefMethod (List Int) :=
  ⟨⟨popName,1,fun _ xs _ => xs.tail,fun _ xs _ => boolean (!xs.isEmpty)⟩,fun _ => popped⟩

def countItems : Observer (List Int) := ⟨sizeName,1,fun _ xs => xs.length⟩

def publicAPI (V : Queue.View) : Protocol (List Int) :=
  ⟨storageView V,[putValue],[getValue],[countItems]⟩

variable {p : Program} {V : Queue.View}

theorem openBorrow (spec : Spec p V) : Build p (storageView V) := by
  rintro ⟨name,root,base,n⟩ s ⟨bs,sc⟩ γ i a e k vs scopes slots type ptr cap range pos lim room
  change sc = [s,{}] at scopes
  change bs.size = root at slots
  subst sc root
  let f : Fresh := ⟨bs,name,s,[{}],atSlot base⟩
  have rule := spec.construct f γ 0 (List.replicate n 0) i a e k vs type ptr
  rw [List.length_replicate] at rule
  intro w Φ F next
  apply rule cap range pos lim room w Φ F
  intro branch out ev
  iintro ⟨W,⟨%facts,H⟩,F⟩
  dsimp only [storageView,place,f,Fresh.site]
  obtain ⟨rfl,rfl,made,live⟩ := facts
  iapply next _ _ _
  iframe W F
  isplitr
  · ipureintro
    exact ⟨rfl,rfl,⟨made.scopes,made.size,made.prior,made.retired⟩,live⟩
  dsimp only [storageView,place]
  iexact H

theorem closeBorrow (spec : Spec p V) : Framework.Borrowed.Destroy p (storageView V) := by
  intro r γ x m k vs live w Φ F next
  apply spec.destroy (place r) γ 0 r.size x m k vs live w Φ F
  intro branch out ev
  iintro ⟨W,⟨%xs,%facts,A⟩,F⟩
  dsimp only [place]
  obtain ⟨rfl,rfl,dead,sz,_⟩ := facts
  iapply next _ _ _
  iframe W F
  iexists xs
  isplitr
  · ipureintro
    exact ⟨rfl,rfl,⟨dead.scopes,dead.size,dead.retired,dead.same⟩,sz⟩
  iexact A

theorem expose (spec : Spec p V) : Contract p (publicAPI V) := by
  refine ⟨openBorrow spec,closeBorrow spec,?_,?_,?_⟩
  · intro op mem r xs z fits
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨pushWrites (place r) r.size xs,fun _ h => h.2,
      spec.push (place r) 0 r.size xs z fits⟩
  · intro op mem r xs i z away
    obtain rfl := List.mem_singleton.mp mem
    have outside : (place r).outside (atSlot i) := by
      have := show ¬(r.root ≤ i ∧ i ≤ r.root + 4 ∨ i = r.base) from away
      change i < r.root ∨ r.root + 4 < i
      omega
    exact ⟨popWrites (place r) (atSlot i) xs,
      fun _ h => h.2.imp Or.inl id,spec.pop (place r) 0 r.size xs (atSlot i) 0 z outside⟩
  · intro op mem r xs
    obtain rfl := List.mem_singleton.mp mem
    exact spec.size (place r) 0 r.size xs

instance : Interface (Spec p V) (List Int) p (publicAPI V) := ⟨expose⟩

end Theseus.Applications.Bounded
