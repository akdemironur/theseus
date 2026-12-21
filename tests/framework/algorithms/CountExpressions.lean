import CountRuns
import CountResolve
import Theseus.Framework.AlgorithmTemplate

/-! Replay each specialization expression inside bounded::instances
from its own caller cut. This does not assume that the four calls use
the same mutable input cursor or that their activations commute. -/
namespace Theseus.Tests.CountExpressions
open Framework Framework.Algorithm Framework.Algorithm.Count CountSelection
open Library Logic Logic.Indexed Logic.Iter
structure CallSites where
  call : String
  first : String
  cast : String
  last : String
  literal : String
  cursor : Param
  sentinel : Param

/-- Read only locations at the call. Read identities from declarations,
so a swapped or captured operand still fails the independent site check. -/
def readCall (t : Kind) (r : Mode) : Part.Query CallSites := do
  let body := caller.fn.body
  let (call,i,j) := positions t r
  let (cursor,_) ← Part.binding (← Part.statement body i)
  let (sentinel,_) ← Part.binding (← Part.statement body j)
  let e ← Part.expression (← Part.statement body call)
  let a ← Part.operand e 0
  let b ← Part.operand e 1
  let v ← Part.operand b 0
  let c ← Part.operand e 2
  return ⟨e.info.atLoc,a.info.atLoc,b.info.atLoc,v.info.atLoc,c.info.atLoc,cursor,sentinel⟩

def callSites (t : Kind) (r : Mode) :=
  Framework.checked (readCall t r) (by cases t <;> cases r <;> rfl)

def varId (t : Kind) (r : Mode) : Fin 2 → String
  | 0 => (callSites t r).cursor.id
  | 1 => (callSites t r).sentinel.id

def key (t : Kind) : Int := match t with | .signed => 2 | .unsigned => 1
def values (t : Kind) : List Int :=
  match t with | .signed => [2,1,2,2] | .unsigned => [1,1,3,0]

variable (t : Kind) (r : Mode)
theorem bindings :
    (callSites t r).cursor = ⟨varId t r 0,(dict t r).iterator,false⟩ ∧
    (callSites t r).sentinel = ⟨varId t r 1,(dict t r).iterator,false⟩ ∧
    varId t r 0 ≠ varId t r 1 := by
  cases t <;> cases r <;> exact ⟨rfl,rfl,by decide⟩

def info := Dict.info (callSites t r).call .int
def left := Dict.var (callSites t r).first (dict t r).iterator (varId t r 0)
def right := Expr.cast (Dict.info (callSites t r).cast (dict t r).iterator .lvalue) "NoOp"
  (Dict.var (callSites t r).last (dict t r).iterator (varId t r 1))
def needle := Expr.lit (Dict.info (callSites t r).literal t.ty) (key t)
def expression := Expr.specialization (info t r) (dict t r).name
  [left t r,right t r,needle t r]

def site : Occurrence.At Pair.a ⟨``Pair.a,[slot t r,0]⟩ caller.key caller.signature 13
    (.expr (expression t r)) :=
  ⟨caller,rfl,rfl,rfl,by cases t <;> cases r <;> rfl⟩

def range : Count.Range (dict t r) :=
  ⟨⟨1,0,(dict t r).elem,4⟩,0,4,key t,CountRuns.cursor (dict t r) 2,CountRuns.cursor (dict t r) 3,
    rfl,by change 4 ≤ 4; decide,by cases t <;> cases r <;> constructor <;> decide,
    by change 2 ≠ 3; decide,by change 2 ≠ 1; decide⟩

def array : Block :=
  {storage := .auto,size := 4,ty := some t.ty,fill := .uninit
   cells := Std.TreeMap.ofList (((values t).map Value.num).zipIdx.map Prod.swap)}

def memory : Memory :=
  let d := dict t r
  {blocks := #[none,some (array t),some (CountRuns.ptr d 0),some (CountRuns.ptr d 4),
    if r = .raw then none else some (CountRuns.record d 2),
    if r = .raw then none else some (CountRuns.record d 3)]
   scopes := [{names := [(varId t r 0,(range t r).it.loc),(varId t r 1,(range t r).stop.loc)]}]}

theorem roots :
    Attached (dict t r) (memory t r) (range t r).it ∧
    Attached (dict t r) (memory t r) (range t r).stop := by
  have eq : (dict t r).mode = r := by cases t <;> cases r <;> rfl
  constructor
  · refine ⟨fun h => by simp [range,CountRuns.cursor,h],fun h => ⟨CountRuns.record (dict t r) 2,
      ⟨?_,?_,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rfl⟩,rfl,
      ⟨(dict t r).field,false,some ⟨2,0⟩,0⟩,?_,rfl⟩⟩
    · simp [range,CountRuns.cursor,h]
    · have mode := eq.symm.trans h
      subst r
      simp [range,CountRuns.cursor,memory,h]
    · simp [CountRuns.record]
  · refine ⟨fun h => by simp [range,CountRuns.cursor,h],fun h => ⟨CountRuns.record (dict t r) 3,
      ⟨?_,?_,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rfl⟩,rfl,
      ⟨(dict t r).field,false,some ⟨3,0⟩,0⟩,?_,rfl⟩⟩
    · simp [range,CountRuns.cursor,h]
    · have mode := eq.symm.trans h
      subst r
      simp [range,CountRuns.cursor,memory,h]
    · simp [CountRuns.record]

theorem input : Inputs (range t r) (memory t r) (values t) := by
  have kind : (dict t r).kind = t := by cases t <;> cases r <;> rfl
  have ty : (array t).ty = some (range t r).owner.ty :=
    by cases t <;> cases r <;> rfl
  refine ⟨⟨by change 1 ≠ 0; decide,by change 0 < 4; decide,
    ⟨array t,rfl,rfl,ty,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,(roots t r).1,(roots t r).2,?_,?_,?_,?_⟩
  · cases t <;> rfl
  · rw [kind]
    cases t <;> simp [values,Search.Scalar.fits]
    all_goals intro x hx; rcases hx with rfl|rfl|rfl|rfl <;> decide
  · cases t <;> decide
  · change 6 + (dict t r).slots (values t).length ≤ 2^31
    cases t <;> cases r <;> decide

theorem prepared : Suffix (range t r) (memory t r) (range t r).first (values t)
    (CountRuns.ptr (dict t r) 0) := by
  have h := input t r
  refine ⟨⟨h.live.span (Nat.zero_le _) (range t r).endBound,h.left,h.right,
    ⟨by change 2 ≠ 0; decide,rfl,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rfl⟩,
    CountRuns.ptr (dict t r) 4,by change 3 ≠ 0; decide,rfl,Nat.zero_lt_one,rfl,rfl,rfl,rfl,
    trivial,rfl⟩,h.length,?_⟩
  intro j x idx
  have lt : j < 4 := by
    have := (List.getElem?_eq_some_iff.mp idx).choose
    cases t <;> simpa [values] using this
  refine ⟨array t,by change 1 ≠ 0; decide,rfl,?_,?_,rfl,rfl,?_,?_,rfl⟩
  · change 0+j < 4; omega
  · cases t <;> cases r <;> rfl
  · have single : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases single with rfl|rfl|rfl|rfl <;> cases t <;> simp [values] at idx
    all_goals subst x; rfl
  · unfold Dict.elem
    cases (dict t r).kind <;> trivial

theorem operands :
    Eval Pair.a (left t r) (memory t r) (.loc (range t r).it.loc) (memory t r) ∧
    Eval Pair.a (right t r) (memory t r) (.loc (range t r).stop.loc) (memory t r) ∧
    Eval Pair.a (needle t r) (memory t r) (.num (range t r).key) (memory t r) := by
  refine ⟨Eval.var ?_,Eval.cast (Eval.var ?_) (by decide) rfl,?_⟩
  · cases t <;> cases r <;> rfl
  · cases t <;> cases r <;> rfl
  · unfold needle
    have act : literal (Dict.info (callSites t r).literal t.ty) (key t) = .num (range t r).key := by
      cases t
      · change convert .int 2 = .num 2
        simp [convert,Ty.modulus,Ty.bits,Ty.signed,show (Ty.int == Ty.bool) = false by rfl]
      · rfl
    rw [←act]
    exact Eval.lit

theorem rule {γ : Iris.GName} {k : Code} {vs : Stack} (phase : Object.Ordinary k)
    {e : Expr} (actual : (Occurrence.Node.stmt caller.fn.body).atPath [slot t r,0] =
      some (.expr e)) :
    Rule γ Pair.a (.live (.eval e :: k) vs (memory t r)) (memory t r)
      (borrowed γ (range t r) 0 (values t)) k vs
      (result γ (range t r) (memory t r) (values t)) := by
  have found := (site t r).resolves
  cases actual.symm.trans found
  obtain ⟨l,rhs,k'⟩ := operands t r
  exact (accepted t r).implementation.apply (input t r) phase l rhs k'

theorem witness :
    ∃ out, To Pair.a (.live [.eval (expression t r)] [] (memory t r))
        (.live [] [.num (if t = .signed then 3 else 2)] out) ∧
      RollbackTrace.Walk Pair.a .all (.live [.eval (expression t r)] [] (memory t r))
        [] (.live [] [.num (if t = .signed then 3 else 2)] out) ∧
      Changes (memory t r) out (if r = .raw then 2 else 15) (· = 2) := by
  obtain ⟨l,b,z⟩ := operands t r
  have h := accepted t r
  have facts := input t r
  obtain ⟨out,done,path⟩ := h.provider.evaluate (i := info t r) (vs := []) (k := [])
    h (prepared t r) facts.small facts.room (fun _ _ => rfl) l b z
  have value : ((values t).count (range t r).key : Int) = (if t = .signed then 3 else 2) := by
    cases t <;> rfl
  have charged : (dict t r).slots (values t).length = (if r = .raw then 2 else 15) := by
    cases t <;> cases r <;> rfl
  rw [value,charged] at path
  have ch := done.change.trans (Changes.holes out (if r = .raw then 2 else 15) _)
  rw [Nat.zero_add] at ch
  exact ⟨_,path,LifetimeComposition.progress path,ch⟩

#print axioms bindings
#print axioms rule
#print axioms witness
end Theseus.Tests.CountExpressions
