import HistCompare
import HistMove
import ReuseCount

/-! A same-signature edit to a transitive method. The complete caller
body stays byte-for-byte the same in the two imported programs. -/
namespace History.Operator
open Theseus Theseus.Framework Theseus.Framework.Binding
open Theseus.Framework.Revalidate Count.Witness

def first := cpp_select% (select Pair.histMove_declarations
  (.method "bounded::Position<int>" "operator!=") (some "bool (const Position<int> &) const"))
def second := cpp_select% (select Pair.histCompare_declarations
  (.method "bounded::Position<int>" "operator!=") (some "bool (const Position<int> &) const"))
def caller := cpp_select% (select Pair.histMove_declarations (.free "hit_count")
  (some "int (bounded::Position<int> &, const bounded::Position<int> &, int)"))
def later := cpp_select% (select Pair.histCompare_declarations (.free "hit_count")
  (some "int (bounded::Position<int> &, const bounded::Position<int> &, int)"))

def calls (f : Func) : Option String := do
  let .expr (.call _ key _) ← (Occurrence.Node.stmt f.body).atPath [1,0] | none
  pure key

def symbol (f : Func) : Option (Ty × String) := do
  let .expr (.binary i op _ _) ← (Occurrence.Node.stmt f.body).atPath [0,0,0] | none
  pure (i.ty,op)

def observe (f : Func) (m : Memory) (l r : Addr) : Option (Memory × Value) := do
  let (ty,op) ← symbol f
  (binaryOp m ty op (.ptr l) (.ptr r)).toOption

theorem distinguish :
    Logic.Iter.Live (start 7 7) site.array ∧
    symbol first.fn = some (.bool,"!=") ∧ symbol second.fn = some (.bool,"==") ∧
    observe first.fn (start 7 7) (site.array.addr 0) (site.array.addr 1) =
      some (start 7 7,.num 1) ∧
    observe second.fn (start 7 7) (site.array.addr 0) (site.array.addr 1) =
      some (start 7 7,.num 0) :=
  ⟨range 7 7,rfl,rfl,rfl,rfl⟩

def trace : Plan := .both (.site caller.key 11 [1,0]) (.call first.key)

def world (p : Program) : World Unit := ⟨p,⟨[],[],0⟩,(),[]⟩

theorem transitive :
    caller.fn = later.fn ∧ first.key = second.key ∧ first.signature = second.signature ∧
    calls caller.fn = some first.key ∧ calls later.fn = some second.key ∧
    (trace.capture (world Pair.histMove)).1 = (trace.capture (world Pair.histCompare)).1 ∧
    (trace.capture (world Pair.histMove)).1 ≠ none ∧
    ¬Holds Pair.histCompare (read Pair.histMove first.key) ∧
    trace.capture (world Pair.histMove) ≠ trace.capture (world Pair.histCompare) := by
  have rejected : ¬Holds Pair.histCompare (read Pair.histMove first.key) := by
    intro h
    have bad : some (Ty.bool,"==") = some (Ty.bool,"!=") :=
      congrArg (fun f => f.bind symbol) h.first
    contradiction
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,rejected,fun h => ?_⟩
  · intro h
    cases h
  · apply rejected
    have eq : read Pair.histMove first.key = read Pair.histCompare first.key :=
      congrArg (fun x : trace.Inputs => x.2) h
    rw [eq]
    exact fresh _ _

#print axioms distinguish
#print axioms transitive
end History.Operator
