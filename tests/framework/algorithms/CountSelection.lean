import A
import Theseus.Framework.AlgorithmCount
import Theseus.Framework.SelectionMode
import Theseus.Framework.Projection

/-! The public A header is imported with the same include root as the
combined client. Resolve each overload and read the actual telescope and
record field. The provider supplies the source locations independently.
The schema builds the expected expressions, including conversions and
operator calls, before comparing the entire expansion with the import. -/
namespace Theseus.Tests.CountSelection
open Framework Framework.Algorithm Framework.Algorithm.Count Library.Search

def selected : Library.Search.Scalar → Mode → Definition Pair.a
  | .signed, .raw => cpp_select% (select Pair.a_declarations (.free "hit_count")
      (some "int (const int *&, const int *const &, int)"))
  | .unsigned, .raw => cpp_select% (select Pair.a_declarations (.free "hit_count")
      (some "int (const unsigned int *&, const unsigned int *const &, unsigned int)"))
  | .signed, .object => cpp_select% (select Pair.a_declarations (.free "hit_count")
      (some "int (bounded::Position<int> &, const bounded::Position<int> &, int)"))
  | .unsigned, .object => cpp_select% (select Pair.a_declarations (.free "hit_count")
      (some "int (bounded::Position<unsigned int> &, const bounded::Position<unsigned int> &, unsigned int)"))

def header (pos : String) := "examples/deterministic/count.hpp:" ++ pos

def sites : Sites where
  deref := header "8:39"
  readField := header "8:40"
  increment := header "10:5"
  writeField := header "10:7"
  selfRef := header "11:12"
  selfPtr := header "11:13"
  first := header "13:55"
  other := header "13:66"
  initial := header "20:14"
  test := header "21:10"
  receiver := header "21:13"
  stop := header "21:16"
  compare := header "22:9"
  cursor := header "22:10"
  key := header "22:16"
  bump := header "22:21"
  counter := header "22:23"
  advance := header "23:5"
  advanceArg := header "23:7"
  result := header "25:10"

def read (t : Library.Search.Scalar) (r : Mode) : Except (List String) Dict := do
  let f := (selected t r).fn
  let i ← Part.formal f 0
  let j ← Part.formal f 1
  let k ← Part.formal f 2
  let h ← Part.binding (← Part.statement f.body 0)
  let cls := "bounded::Position<" ++ Template.spelling ⟨t,0⟩ ++ ">"
  let field ← (← Framework.layout Pair.a cls).member 0
  let deref ← select Pair.a_declarations (.method cls "operator*")
  let inc ← select Pair.a_declarations (.method cls "operator++")
  let cmp ← select Pair.a_declarations (.method cls "operator!=")
  let other ← Part.formal cmp.fn 1
  if plain : isVirtual f.name = false ∧ isVirtual deref.key = false ∧
      isVirtual inc.key = false ∧ isVirtual cmp.key = false then
    let provider : Provider := ⟨cls,f.name,deref.key,inc.key,cmp.key,sites,
      plain.1,plain.2.1,plain.2.2.1,plain.2.2.2⟩
    return ⟨provider,t,r,i.id,j.id,k.id,h.1.id,field.field.id,other.id⟩
  else throw ["expected direct calls to the algorithm and iterator operators"]

def dict : Library.Search.Scalar → Mode → Dict
  | .signed, .raw => cpp_select% (read .signed .raw)
  | .unsigned, .raw => cpp_select% (read .unsigned .raw)
  | .signed, .object => cpp_select% (read .signed .object)
  | .unsigned, .object => cpp_select% (read .unsigned .object)

def index : Library.Search.Scalar → Mode → Nat
  | .signed,.raw => 9
  | .unsigned,.raw => 10
  | .signed,.object => 11
  | .unsigned,.object => 12

variable (t : Library.Search.Scalar) (r : Mode)

theorem accepted : Accepted Pair.a (dict t r) := by
  let d := dict t r
  have mode : d.mode = r := by cases t <;> cases r <;> rfl
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · cases t <;> cases r <;> rfl
  · intro f hf
    change f ∈ (match d.mode with | .raw => [] | .object => [d.deref,d.increment,d.unequal]) at hf
    rw [mode] at hf
    cases r <;> simp at hf
    all_goals rcases hf with rfl|rfl|rfl <;> cases t <;> rfl
  · intro f hf
    change f ∈ (match d.mode with | .raw => [] | .object => [d.layout]) at hf
    rw [mode] at hf
    cases r <;> simp at hf
    all_goals subst f; cases t <;> rfl
  · cases t <;> cases r <;> decide
  · intro b hb
    have hb : b = ([0,0],d.counter) := List.mem_singleton.mp hb
    subst b
    exact ⟨_,rfl⟩
  · intro h hh
    change h ∈ [⟨.initialize,[0,0,0],d.zero,0⟩,d.testHole,d.accessHole,d.compareHole,
      d.updateHole,d.advanceHole,d.resultHole] at hh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · cases t <;> cases r <;> decide
  · cases t <;> cases r <;> decide

theorem exactSelection : (selected t r).key = (dict t r).name ∧
    Pair.a.funcs[index t r]? = some (selected t r).fn := by
  cases t <;> cases r <;> exact ⟨rfl,rfl⟩

def site (h : Hole) (mem : h ∈ (dict t r).schema.holes) :=
  (accepted t r).toChecked.atHole ``Pair.a (selected t r) (exactSelection t r).1 (index t r)
    (exactSelection t r).2 h mem

theorem linked {p : Program} (link : Header.Linked Pair.a p) :
    Accepted p (dict t r) := (accepted t r).link link

#print axioms accepted
#print axioms exactSelection
#print axioms linked
end Theseus.Tests.CountSelection
