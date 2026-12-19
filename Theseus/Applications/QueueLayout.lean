import Theseus.Framework.PairConstructor
import Theseus.Library.Queue.Construction
import Theseus.Library.Queue.Record

namespace Theseus.Applications.Bounded
open Logic Logic.Indexed Library Library.Queue Library.Circular Framework
open Framework.RecordPair

def ctor := cpp_select% (definition library ctorName)
def record := cpp_select% (Framework.layout library cls)

def parameters (f : Fresh) (n : Nat) : Parameters :=
  ⟨cls,f.site.loc,ctor.fn.params[1]!, .ptr f.base,ctor.fn.params[2]!, .num n⟩

def state (f : Fresh) (n k : Nat) : Memory :=
  ⟨f.objects n f.building k,f.named :: f.rest⟩

def stage (f : Fresh) (n k : Nat) := activation (parameters f n) (state f n k)

variable {p : Program} {f : Fresh} {n : Nat} {i : Info}

theorem element (r : Range f.before f.base n) (k : Nat) :
    (stage f n k).element f.site.loc = .ok f.building := by
  have seen : (stage f n k).blocks[f.site.root]? = some (some f.building) := by
    simp only [stage,activation,extend,state,Fresh.objects,Fresh.site,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  simp only [Memory.element,Memory.storageAt,Site.loc,seen,show f.site.root ≠ 0 from Fresh.nz r,↓reduceIte]
  rfl

theorem owner (r : Range f.before f.base n) (k : Nat) :
    fieldOwner (stage f n k) none = .ok (.loc f.site.loc) := by
  apply receiver (a := parameters f n) _ (element r k) rfl
  · rfl
  simp [state,Fresh.objects]

theorem install (r : Range f.before f.base n) (u : Field) :
    (stage f n (u.number-1)).initField (.loc f.site.loc) ⟨u.id,u.ty,false⟩
      (u.value f.site (Buffer.borrow [] n)) = .ok (stage f n u.number) := by
  have slot : (stage f n (u.number-1)).element (u.addr f.site) = .ok (f.pending u) := by
    have present : (stage f n (u.number-1)).blocks[(u.addr f.site).block]? =
        some (some (f.pending u)) := by
      cases u <;> simp only [stage,activation,extend,state,Fresh.objects,
        Field.addr,Field.number,Fresh.site,Array.getElem?_push,Array.size_push]
      all_goals repeat' first | rfl | omega | split
    have nz := Nat.ne_of_gt (Nat.zero_lt_of_lt (u.address f.site).1)
    simp only [Memory.element,Memory.storageAt,present,nz,↓reduceIte]
    rfl
  have field : (stage f n (u.number-1)).member (.loc f.site.loc) u.id = .ok (.loc (u.addr f.site)) := by
    simp only [Memory.member,Memory.recordAt,element r,Bind.bind,Except.bind]
    cases u <;> rfl
  have change : (stage f n (u.number-1)).initScalar (u.addr f.site)
      (u.value f.site (Buffer.borrow [] n)) = .ok (stage f n u.number) := by
    simp only [Memory.initScalar,slot,Bind.bind,Except.bind,Pure.pure,Except.pure]
    have ok : (u.addr f.site).index = 0 ∧ (f.pending u).size = 1 ∧
        (f.pending u).phase = .reserved ∧ (f.pending u).scalarPrefix = none := ⟨rfl,rfl,rfl,rfl⟩
    rw [ite_eq_left ok]
    cases u <;> simp (disch := omega) [stage,activation,extend,state,Fresh.objects,
      Field.addr,Field.number,Fresh.site,Array.setIfInBounds,Array.set_push,Nat.add_assoc] <;> rfl
  cases u <;> simp only [Memory.initField,field,change,Bind.bind,Except.bind] <;> rfl

theorem reserved (f : Fresh) :
    f.started = ⟨f.objects 0 f.building 0,f.named :: f.rest⟩ := rfl

private theorem allocated (f : Fresh) (n : Nat) :
    f.completed n = ⟨f.allocated n f.building,f.named :: f.rest⟩ := rfl

theorem publish (f : Fresh) (n : Nat) :
    (Method.padded (state f n 4) 3).onExit "" (.loc f.site.loc) = f.after n := by
  have pres : (f.completed n).blocks[f.site.root]? = some (some f.building) := by
    simp only [allocated,Fresh.allocated,Fresh.objects,Fresh.site,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  change (f.completed n).onExit "" (.loc f.site.loc) = _
  simp only [Memory.onExit,Memory.markLive,Site.loc,pres,
    show (f.completed n).scopes = f.named :: f.rest from rfl]
  change Memory.mk ((f.completed n).blocks.setIfInBounds f.bs.size (some f.site.header))
    (f.scheduled :: f.rest) = _
  simp [allocated,Fresh.after,Fresh.allocated,Fresh.objects,Array.setIfInBounds,Array.set_push,
    Nat.add_assoc]

theorem direct (r : Range f.before f.base n) :
    Method.Direct f.started f.site.loc f.building cls := by
  refine ⟨Fresh.nz r,?_,Nat.zero_lt_one,rfl,.inr (.inr rfl),rfl,rfl,rfl,r.runtime⟩
  simp only [reserved,Fresh.objects,Site.loc,Fresh.site,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

theorem live (r : Range f.before f.base n) :
    (f.after n).phaseAt f.site.root = some .live := by
  simp [Memory.phaseAt,show f.site.root ≠ 0 from Fresh.nz r,f.after_root n]
  rfl

end Theseus.Applications.Bounded
