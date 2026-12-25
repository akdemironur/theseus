import Theseus.MemoryLaws
import Theseus.Library.IntList.ClientContext
import Theseus.Library.Queue.ClientArray

/-! Locations are obtained from the three successive declarations.
Each list constructor publishes two blocks and retires its own receiver. -/
namespace Theseus.Library.IntList.Caller
open Logic Logic.Indexed

def first (f : File) : Fresh := ⟨({} : Memory).blocks,f.a,{},[{}]⟩
def second (f : File) (m : Memory) : Fresh := ⟨m.blocks,f.b,(first f).scheduled,[{}]⟩
def cell (f : File) (m out : Memory) : Automatic.Site :=
  ⟨f.out,out.blocks,(second f m).scheduled,[{}]⟩
def positions (f : File) (m out : Memory) : Places :=
  ⟨(first f).site.root,(second f m).site.root,out.blocks.size⟩

variable {f : File} {m out : Memory} {V : View} {z : Int}

theorem second_before (one : Created (first f) m) : (second f m).before = m := by
  simp only [second,Fresh.before,show [_,{}] = m.scopes from one.scopes.symm]

theorem cell_before (two : Created (second f m) out) : (cell f m out).before = out := by
  simp only [cell,Automatic.Site.before,show [_,{}] = out.scopes from two.scopes.symm]

private theorem classify {obj : Fresh} {i : Nat} {b : Block} (step : Created obj out)
    (live : out.blocks[i]? = some (some b)) :
    footprint obj.site [] i ∨ obj.bs[i]? = some (some b) := by
  by_cases old : i < obj.bs.size
  · exact .inr ((step.other i old).symm.trans live)
  have high := (Array.getElem?_eq_some_iff.mp live).choose
  have ne : i ≠ obj.bs.size+2 := by rintro rfl; rw [step.retired] at live; cases live
  have size := step.size
  exact .inl (.inl (show obj.bs.size ≤ i ∧ i ≤ obj.bs.size+1 from by omega))

private theorem lexical (one : Created (first f) m) :
    let loc := cell f m out
    (loc.install (loc.liveInt z)).scopes = [(positions f m out).scope f,{}] := by
  have ne : (first f).bs.size ≠ m.blocks.size := by have := one.size; omega
  have diff : (.loc (first f).site.loc : Value) != .loc (second f m).site.loc := by
    change (!((first f).bs.size == m.blocks.size && true)) = true
    simp [ne]
  simp only [cell,Automatic.Site.install,second,Fresh.scheduled,Memory.schedule,Fresh.named]
  simp [first,second,Fresh.site,Site.loc] at diff
  simp [first,Fresh.site,Site.loc,diff,positions,Places.scope,Places.out,
    Places.a,Places.b,second,Automatic.Site.addr]

theorem declared (names : f.Distinct) (one : Created (first f) m)
    (left : V.live m (first f).site []) (two : Created (second f m) out)
    (right : V.live out (second f m).site []) :
    let loc := cell f m out
    Context V (loc.install (loc.liveInt z)) f (positions f m out) [] [] := by
  intro loc
  let done := loc.install (loc.liveInt z)
  have keep : ∀ j, j < out.blocks.size → done.blocks[j]? = out.blocks[j]? := by
    intro j lt
    simp [done,loc,cell,Automatic.Site.install,Array.getElem?_push,Nat.ne_of_lt lt]
  have mid := V.extend left two.other two.runtime
  have rt : done.constantFloor = none := by rfl
  have size : done.blocks.size = out.blocks.size + 1 := Array.size_push _
  refine ⟨⟨V.extend mid keep rt,V.extend right keep rt,?_,?_,?_,?_,?_⟩,names,lexical one⟩
  · intro j firstOwn secondOwn
    have inside := V.bound left firstOwn
    rcases secondOwn with ⟨lo,_⟩ | bad
    · exact Nat.not_le_of_lt inside lo
    · exact inside_nil bad
  · exact fun mem => (Nat.lt_irrefl out.blocks.size) (V.bound mid mem)
  · exact fun mem => (Nat.lt_irrefl out.blocks.size) (V.bound right mem)
  · change out.blocks.size < done.blocks.size
    omega
  · intro i b live
    by_cases eq : i = out.blocks.size
    · subst i
      have present : done.blocks[out.blocks.size]? = some (some (loc.liveInt z)) := loc.present _
      cases Option.some.inj (Option.some.inj (live.symm.trans present))
      exact .inr (.inr ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩)
    have high : i < done.blocks.size := (Array.getElem?_eq_some_iff.mp live).choose
    have lt : i < out.blocks.size := by omega
    rcases classify two ((keep i lt).symm.trans live) with own | old
    · exact .inr (.inl own)
    rcases classify one old with own | original
    · exact .inl own
    cases i <;> simp [first] at original

end Theseus.Library.IntList.Caller
