import Theseus.Framework.Algorithm
import Theseus.Applications.Seek.Body

/-! Selection of the materialized first-match family. Source locations
    are remapped by the same label table for every operator. Binding
    identifiers and typed operands occur in the checked whole body. -/
namespace Theseus.Tests.SeekSchema
open Framework Framework.Algorithm Applications.Seek Library Library.Search
open Logic Logic.Indexed

variable [l : Labels] (d : Template) (δ : Symbols) (n : Names) (mode : Mode)

def localType : Ty := match mode with
  | .raw => d.ptr
  | .object => d.cursorTy

def startHole : Hole := match mode with
  | .raw => ⟨.initialize,[0,0,0],Sites.remap l.site
      (Source.endpoint d n "37:19" "37:28" d.firstField),0⟩
  | .object => ⟨.initialize,[0,0,0,0],Sites.remap l.site
      (Source.endpoint d n "29:21" "29:30" d.firstField),0⟩

def stopHole : Hole := match mode with
  | .raw => ⟨.initialize,[1,0,0],Sites.remap l.site
      (Source.endpoint d n "38:20" "38:29" d.lastField),0⟩
  | .object => ⟨.initialize,[1,0,0,0],Sites.remap l.site
      (Source.endpoint d n "30:22" "30:31" d.lastField),0⟩

def moreHole : Hole := ⟨.more,[2,0,0],Marked.more d n mode,mode.extra 2⟩
def currentHole : Hole := ⟨.current,[2,0,1,0,0],Marked.current d n mode,mode.extra 1⟩
def comparison : Hole := ⟨.compare,[2,0,1],Marked.mismatch d n mode,mode.extra 1⟩
def increment : Hole := ⟨.advance,[2,1,0,0],Marked.step d n mode,mode.extra 1⟩
def observe : Hole := ⟨.observe,[3,0],Marked.resultExpr d n mode,0⟩

def holes : List Hole := [startHole d n mode, stopHole d n mode, moreHole d n mode,
  currentHole d n mode, comparison d n mode, increment d n mode, observe d n mode]

def schema : Schema :=
  let names := δ.locals mode
  ⟨Marked.algorithm d names mode,
    [([0,0],⟨names.it,localType d mode,false⟩),([1,0],⟨names.stop,localType d mode,false⟩)],
    [Sites.function l.site (Source.deref d),Sites.function l.site (Source.increment d),
      Sites.function l.site (Source.equal d δ.equal),Sites.function l.site (Source.unequal d δ.unequal)],
    [Source.rangeRecord d,Source.cursorRecord d],holes d names mode⟩

theorem atPath (h : Hole) (mem : h ∈ holes d n mode) :
    (Occurrence.Node.stmt (Marked.algorithm d n mode).body).atPath h.path = some (.expr h.term) := by
  simp only [holes,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases mode <;> rfl

variable {d δ} {p : Program}

theorem expand (m : MatchesAt p d δ) : Algorithm.Checked p (schema d δ mode) := by
  refine ⟨m.search mode,?_,?_,(m.shape.locals mode).distinct,?_,atPath d (δ.locals mode) mode⟩
  · intro f hf
    simp only [schema,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact m.read
    · exact m.inc
    · exact m.eq
    · exact m.ne
  · intro r hr
    simp only [schema,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact m.range
    · exact m.cursor
  · intro b hb
    simp only [schema,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl <;> cases mode <;> exact ⟨_,rfl⟩

/-- Reconstruct the entire public search dictionary from both selected
    instances. Fresh operator binders are a separate input. -/
theorem recover (fresh : δ.Fresh) (c : ∀ a, Algorithm.Checked p (schema d δ a)) :
    MatchesAt p d δ :=
  ⟨fresh,(c .raw).layout (Source.rangeRecord d) (by simp [schema]),
    (c .raw).layout (Source.cursorRecord d) (by simp [schema]),
    (c .object).operator (Sites.function l.site (Source.deref d)) (by simp [schema]),
    (c .object).operator (Sites.function l.site (Source.increment d)) (by simp [schema]),
    (c .object).operator (Sites.function l.site (Source.equal d δ.equal)) (by simp [schema]),
    (c .object).operator (Sites.function l.site (Source.unequal d δ.unequal)) (by simp [schema]),
    fun a => (c a).body⟩

theorem realize (fresh : δ.Fresh) (c : ∀ a, Algorithm.Checked p (schema d δ a)) (layout : Layout d) :
    Spec p d :=
  genericAt (recover fresh c) layout

end Theseus.Tests.SeekSchema
