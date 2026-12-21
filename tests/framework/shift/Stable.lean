import Shift
import ClientAB
import ClientBA
import Theseus.StateMatch

/-! Stable names for the single-field receiver fragment. Select each end
independently, including the current table in the executable. Substitute
a canonical field only inside supported bodies. Compare the complete syntax,
including locations, casts, types and operands, then decode the same name
back into the target. The original programs remain the machine inputs. -/
namespace Pair.Stable
open Theseus Theseus.Framework Theseus.Framework.Transport

structure Query where
  origin : String
  owner : String
  method : Option String
  signature : String
  member : String

def Query.target (q : Query) : Target :=
  match q.method with
  | some spelling => .method q.owner spelling
  | none => .destructor q.owner

structure Site (p : Program) where
  decl : Definition p
  cell : Framework.Member p

variable {p q : Program}

def resolve (query : Query) (table : Declarations p) : Except (List String) (Site p) := do
  let owners := table.files.filter fun row =>
    row.2.head?.any (fun d => d.1 == "CXXRecordDecl" && d.2.1 == query.owner)
  unless owners.map Prod.fst == [query.origin] do throw ["record origin"]
  let d ← select table query.target (some query.signature)
  let c ← field table query.owner query.member
  return ⟨d,c⟩

namespace Site

def recordPos (s : Site p) := p.records.findIdx (·.name == s.cell.layout.owner)
def functionPos (s : Site p) := p.funcs.findIdx (·.name == s.decl.key)
def rename (s : Site p) (id : String) : Shift := ⟨s.cell.layout.owner,s.cell.field.id,id⟩
def stable (s : Site p) := s.rename ("field:" ++ s.cell.layout.owner ++ ":0")
def normal (s : Site p) := s.stable.stmt s.decl.fn.body
def move (s : Site p) (t : Site q) := s.rename t.cell.field.id
def operation (s : Site p) (t : Site q) : Method :=
  ⟨Binding.read p s.decl.key,s.decl.fn.result,s.decl.fn.body,t.decl.fn.body,s.cell.layout.record⟩

/-- Retain every candidate, the synthetic receiver and the exact record,
    including its destructor. The supported field cannot be a reference. -/
abbrev Plain (s : Site p) :=
  (p.funcs.filter (·.name == s.decl.key)).length = 1 ∧
  (p.records.filter (·.name == s.cell.layout.owner)).length = 1 ∧
  s.decl.fn.params = [⟨"this",.ptr (.record s.cell.layout.owner),false⟩] ∧
  s.decl.fn.nonThrowing = true ∧ s.cell.slot = 0 ∧
  s.cell.layout.record.fields = [⟨s.cell.field.id,s.cell.field.ty,false⟩] ∧
  s.cell.layout.record.virtuals = [] ∧ s.cell.layout.record.virtualDtor = false ∧
  s.cell.layout.record.aggregateTails.isEmpty = true

abbrev Same (s : Site p) (t : Site q) :=
  s.decl.key = t.decl.key ∧ s.decl.fn.result = t.decl.fn.result ∧
  p.constantFns.contains s.decl.key = q.constantFns.contains t.decl.key ∧
  s.cell.layout.owner = t.cell.layout.owner ∧ s.cell.field.ty = t.cell.field.ty ∧
  s.cell.layout.record.dtor = t.cell.layout.record.dtor

private theorem one {α : Type} {xs : List α} {pred : α → Bool} {x : α}
    (found : xs.find? pred = some x) (len : (xs.filter pred).length = 1) :
    xs.filter pred = [x] := by
  rw [← List.head?_filter] at found
  cases e : xs.filter pred with
  | nil => simp [e] at len
  | cons a tail =>
    rw [e] at found len
    simp at found len
    rw [found,len]

private theorem layoutForm (s : Site p) (plain : s.Plain) :
    s.cell.layout.record =
      ⟨s.cell.layout.owner,[⟨s.cell.field.id,s.cell.field.ty,false⟩],
       s.cell.layout.record.dtor,[],false,[]⟩ := by
  obtain ⟨_,_,_,_,_,fields,virtuals,dtor,tails⟩ := plain
  have name := s.cell.layout.name
  generalize s.cell.layout.record = r at *
  cases r
  simp only [List.isEmpty_iff] at tails
  simp_all

theorem certify (s : Site p) (t : Site q) (left : s.Plain) (right : t.Plain) (same : s.Same t)
    (ok : (s.move t).supports s.decl.fn.body = true)
    (body : (s.move t).stmt s.decl.fn.body = t.decl.fn.body) :
    (s.move t).Checked p q (s.operation t) s.recordPos s.functionPos t.recordPos t.functionPos := by
  obtain ⟨key,result,constant,owner,ty,dtor⟩ := same
  have sf : s.decl.fn = (s.operation t).fn (s.move t).action s.decl.fn.body := by
    change s.decl.fn = ⟨s.decl.key,[⟨"this",.ptr (.record s.cell.layout.owner),false⟩],
      s.decl.fn.result,s.decl.fn.body,true⟩
    rw [← s.decl.name,← left.2.2.1,← left.2.2.2.1]
  have tf : t.decl.fn = (s.operation t).fn (s.move t).action t.decl.fn.body := by
    change t.decl.fn = ⟨s.decl.key,[⟨"this",.ptr (.record s.cell.layout.owner),false⟩],
      s.decl.fn.result,t.decl.fn.body,true⟩
    rw [key,owner,result,← t.decl.name,← right.2.2.1,← right.2.2.2.1]
  have layout : t.cell.layout.record = (s.move t).action.layout s.cell.layout.record := by
    rw [layoutForm s left, layoutForm t right]
    simp [move,rename,Action.layout,Shift.action,Shift.field,owner,ty,dtor]
  have sr := one s.cell.layout.found left.2.1
  have tr := one t.cell.layout.found right.2.1
  have source := one s.decl.found left.1
  have target := one t.decl.found right.1
  obtain ⟨_,_,_,_,_,fields,v,vd,tails⟩ := left
  refine ⟨⟨Binding.fresh _ _,source.trans (congrArg (fun f => [f]) sf),
    ⟨?_,?_⟩,sr,?_,congrArg Instr.exec body,rfl,rfl⟩,?_,?_,?_,?_,
    ⟨_,fields⟩,⟨v,vd,List.isEmpty_iff.mp tails⟩,ok⟩
  · change q.funcs.filter (·.name == s.decl.key) = _
    rw [key]
    exact target.trans (congrArg (fun f => [f]) tf)
  · change q.constantFns.contains s.decl.key = p.constantFns.contains s.decl.key
    exact (congrArg q.constantFns.contains key).trans constant.symm
  · change q.records.filter (·.name == s.cell.layout.owner) = _
    rw [owner]
    exact tr.trans (congrArg (fun r => [r]) layout)
  · exact List.find?_eq_getElem?_findIdx.symm.trans (s.decl.found.trans (congrArg some sf))
  · exact List.find?_eq_getElem?_findIdx.symm.trans (t.decl.found.trans (congrArg some tf))
  · exact List.find?_eq_getElem?_findIdx.symm.trans s.cell.layout.found
  · exact List.find?_eq_getElem?_findIdx.symm.trans (t.cell.layout.found.trans (congrArg some layout))

end Site

-- StateMatch checks exact equality by recursive constructor comparison.
-- The empty store and stack only provide a carrier for the two statements.
private def pack (s : Stmt) : State := .live [.exec s] [] {}

def compareBody (s t : Stmt) (why : String) : Except (List String) (PLift (s = t)) :=
  if ok : (StateMatch.check (pack s) (pack t)).isSome then
    .ok ⟨by
      have e := StateMatch.sound ok
      unfold pack at e
      cases e
      rfl⟩
  else .error [why]

structure Match (p q : Program) where
  src : Site p
  dst : Site q
  normalized : src.normal = dst.normal
  binding : (src.move dst).Checked p q (src.operation dst)
    src.recordPos src.functionPos dst.recordPos dst.functionPos

def normalize (query : Query) (left : Declarations p) (right : Declarations q) :
    Except (List String) (Match p q) := do
  let s ← resolve query left
  let t ← resolve query right
  if hl : s.Plain then
    if hr : t.Plain then
      if hs : s.Same t then
        if ha : (s.move t).supports s.decl.fn.body = true then
          unless t.stable.supports t.decl.fn.body do throw ["target member lookup or unsupported use"]
          let eq ← compareBody s.normal t.normal "normalized body"
          let start ← compareBody ((s.move t).stmt s.decl.fn.body) (t.stable.stmt s.normal) "source encoding"
          let finish ← compareBody (t.stable.stmt t.normal) t.decl.fn.body "target decoding"
          let body := start.down.trans ((congrArg t.stable.stmt eq.down).trans finish.down)
          return ⟨s,t,eq.down,s.certify t hl hr hs ha body⟩
        else throw ["source member lookup or unsupported use"]
      else throw ["signature, key, constant or layout"]
    else throw ["target shape"]
  else throw ["source shape"]

def advance : Query :=
  ⟨"examples/deterministic/a/accumulator.hpp","Accumulator",some "advance","bool () noexcept","value"⟩
def destroy : Query :=
  ⟨"examples/deterministic/b/owner.hpp","OwnerCell",none,"void () noexcept","ptr"⟩

set_option maxHeartbeats 3000000

def matchA := cpp_select% (normalize advance a_declarations clientBA_declarations)
def matchB := cpp_select% (normalize destroy b_declarations clientAB_declarations)

theorem checkedA : ShiftTest.a.Checked a clientBA ShiftTest.advance 0 1 1 6 := matchA.binding
theorem checkedB : ShiftTest.b.Checked b clientAB ShiftTest.destroy 0 1 3 15 := matchB.binding

theorem lookupA :
    clientBA.funcs.find? (·.name == ShiftTest.aShifted.key) = some ShiftTest.aShifted.fn :=
  checkedA.toRealization.toLookup

def shiftedB : Binding.Destructor :=
  ⟨"OwnerCell",ShiftTest.bMapped.layout.record,Binding.read ab ShiftTest.bShifted.key,
    ShiftTest.bShifted.fn,rfl,rfl,rfl,rfl⟩

theorem bindingB : shiftedB.In clientAB 3 15 :=
  ⟨checkedB.shifted,checkedB.targetRecord,checkedB.targetDecl,checkedB.target⟩

#print axioms resolve
#print axioms Site.certify
#print axioms compareBody
#print axioms normalize
#print axioms matchA
#print axioms matchB
#print axioms checkedA
#print axioms checkedB
#print axioms lookupA
#print axioms bindingB

end Pair.Stable
