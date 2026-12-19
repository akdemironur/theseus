import Theseus.Framework.PublishMode
import Theseus.Applications.ChainClear
import Theseus.Library.RecordLocal

namespace Theseus.Applications.Nodes
open Framework Library Library.IntList Logic Logic.Indexed

def place (f : Fresh) : Destination :=
  ⟨cls,f.id,member f.site,dtorName,nodeTy,f.bs.size,f.sc,f.rest⟩

def held (f : Fresh) : Memory :=
  ⟨f.bs.push (some (place f).reserved),f.named :: f.rest⟩

def newList (f : Fresh) : Memory :=
  ⟨((f.bs.push (some (f.site.header .live))).push (some (f.site.member (.ptr .null)))).push none,
    f.scheduled :: f.rest⟩

variable {f : Fresh} {p : Program} {i : Info} {vs : Stack} {k : Code}

theorem effects (runtime : f.before.constantFloor = none) (g : Guarded f.before) :
    Created f (newList f) ∧ Guarded (newList f) ∧ Ready (newList f) f.site [] := by
  have rt : (newList f).constantFloor = none := by
    simpa [Fresh.before,newList,Memory.constantFloor,Fresh.scheduled,Memory.schedule,Fresh.named] using runtime
  have old : ∀ j, j < f.bs.size → (newList f).blocks[j]? = f.bs[j]? := by
    intro j lt
    simp only [newList,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have nonzero : f.bs.size ≠ 0 := g.nz
  refine ⟨⟨rfl,rt,by simp [newList],?_,old⟩,(old 0 (Nat.pos_of_ne_zero nonzero)).trans g,
    ⟨nonzero,?_,⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩,
      .nil,List.Pairwise.nil,fun _ _ => inside_nil⟩⟩
  all_goals
    simp only [newList,Fresh.site,Site.field,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split

theorem make (link : Header.Linked library p) (runtime : f.before.constantFloor = none)
    (g : Guarded f.before) (type : i.ty = ty) (space : f.bs.size + 3 ≤ 2^31) :
    ∃ out, To p (.live (.exec (f.stmt i) :: k) vs f.before) (.live k vs out) ∧
      Created f out ∧ Guarded out ∧ Ready out f.site [] := by
  have reserved : (place f).Reserved (held f) := by
    refine ⟨g.nz,rfl,by simp [held,place],?_⟩
    simpa [Fresh.before,held,Memory.constantFloor,Fresh.named] using runtime
  have room : (held f).blocks.size + 2 ≤ 2^31 := by simp [held]; omega
  have publish : (place f).Publish p ctorName i [] (held f) (held f) (.ptr .null) 1 k vs := by
    cpp_publish link reserved using Method.Arg.none spending 0
  have equal : (place f).published (held f) (.ptr .null) 1 = newList f := by
    simp only [Destination.published,Destination.site,held,place,Array.setIfInBounds,Array.size_push,
      Nat.lt_succ_self,↓reduceDIte,Array.set_push,Nat.lt_irrefl]
    rfl
  refine ⟨_,?_,effects runtime g⟩
  have reserve : f.before.reserveLocal (RecordLocal.binding f.id cls) =
      .ok (held f,f.site.loc) := by
    have limit : ¬2147483648 ≤ f.bs.size := by omega
    simp [Memory.reserveLocal,Memory.reserve,Fresh.before,limit]
    rfl
  refine (RecordLocal.beginCtor reserve).trans ?_
  rw [← equal]
  exact (RecordLocal.noArgs (by simp [ctorCode,ctorName])).trans publish

end Theseus.Applications.Nodes
