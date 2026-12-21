import Theseus.Framework.Binding
import Theseus.Header

/-! The baseline for a declaration shift reselects an operation on
    the enlarged header. At this point it can use an ordinary literal
    prefix link to main. A first match alone would lose later matches
    consulted by the noexcept test. -/
namespace PrefixBinding
open Theseus Framework.Binding

theorem singleton {α : Type} {key : String} {name : α → String} {value : α}
    {rows : List α} (nodup : (rows.map name).Nodup)
    (hit : rows.find? (name · == key) = some value) :
    rows.filter (name · == key) = [value] := by
  induction rows with
  | nil => contradiction
  | cons a tail ih =>
    rw [List.map_cons, List.nodup_cons] at nodup
    rw [List.find?_cons] at hit
    rw [List.filter_cons]
    by_cases found : (name a == key) = true
    · rw [found] at hit
      rw [ite_eq_left found]
      obtain rfl := Option.some.inj hit
      have none : tail.filter (name · == key) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro b mem
        obtain ⟨atB,eq⟩ := List.mem_filter.mp mem
        exact nodup.1 (List.mem_map.mpr ⟨b,atB,(eq_of_beq eq).trans (eq_of_beq found).symm⟩)
      rw [none]
    · rw [Bool.eq_false_iff.mpr found] at hit
      rw [ite_eq_right found]
      exact ih nodup.2 hit

theorem atIndex {α : Type} {xs ys : List α} {i : Nat} {x : α}
    (link : xs = ys.take xs.length) (pos : xs[i]? = some x) : ys[i]? = some x := by
  obtain ⟨valid, _⟩ := List.getElem?_eq_some_iff.mp pos
  rw [link, List.getElem?_take_of_lt valid] at pos
  exact pos

/-- Extend a positive destructor binding from a literal prefix. No
    layout or function renaming and no step simulation occurs here. -/
theorem extend {d : Destructor} {h p : Program} {i j : Nat}
    (declaration : d.In h i j) (link : Header.Linked h p) : d.In p i j := by
  have fn := declaration.binding.first
  rw [d.one] at fn
  have first : h.funcs.find? (·.name == d.call.key) = some d.fn := fn
  have owner : h.records.find? (·.name == d.owner) = some d.record := by
    rw [← List.head?_filter, declaration.layout]
    rfl
  refine ⟨singleton link.uniqueRecords (link.record owner), atIndex link.records declaration.recordAt,
    atIndex link.funcs declaration.fnAt, ?_, (link.constant first).symm.trans declaration.binding.constant⟩
  rw [d.one]
  exact singleton link.uniqueFuncs (link.function first)

#print axioms singleton
#print axioms atIndex
#print axioms extend
end PrefixBinding
