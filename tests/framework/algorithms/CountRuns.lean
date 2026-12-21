import CountSelection
import Theseus.Framework.AlgorithmInvocation
import Theseus.Framework.LifetimeComposition

/-! Real selected A invocations. The searched range starts at 1, so its
first element need not be the array's first. Duplicate, absent and empty
share the allocation but differ in their one-past position. The signed
key is negative. The unsigned key is outside the signed domain. -/
namespace Theseus.Tests.CountRuns
open Framework Framework.Algorithm Framework.Algorithm.Count CountSelection
open Library Logic Logic.Indexed Logic.Iter

inductive Example where
  | empty | duplicate | absent
  deriving DecidableEq

def key : Library.Search.Scalar → Int
  | .signed => -7
  | .unsigned => 4294967295

def data (d : Dict) : Example → List Int
  | .empty => []
  | .duplicate => [0,key d.kind,key d.kind]
  | .absent => [0]

def cursor (d : Dict) (j : Nat) : Cursor :=
  ⟨⟨if d.mode = .raw then j else j+2,0⟩,⟨j,0⟩,0⟩

def range (d : Dict) (e : Example) : Count.Range d :=
  ⟨⟨1,0,d.elem,4⟩,1,1+(data d e).length,key d.kind,cursor d 2,cursor d 3,rfl,
    by cases e <;> simp [data],by cases d.kind <;> simp [Search.Scalar.fits,key],by change 2 ≠ 3; decide,by change 2 ≠ 1; decide⟩

def array (d : Dict) : Block :=
  {storage := .auto, size := 4, ty := some d.elem, fill := .num (key d.kind)
   cells := (∅ : Std.TreeMap Nat Value).insert 1 (.num 0)}

def ptr (d : Dict) (i : Nat) := Method.param d.ptr (.ptr ⟨1,i⟩)

def record (d : Dict) (j : Nat) : Block :=
  {storage := .auto, size := 1, ty := some d.obj, fill := .uninit, cells := ∅
   fields := [⟨d.field,false,some ⟨j,0⟩,0⟩]}

def memory (d : Dict) (e : Example) : Memory :=
  {blocks := #[none,some (array d),some (ptr d 1),some (ptr d (range d e).last),
    if d.mode = .raw then none else some (record d 2),
    if d.mode = .raw then none else some (record d 3)]}

variable (d : Dict) (e : Example)

theorem roots :
    Attached d (memory d e) (range d e).it ∧ Attached d (memory d e) (range d e).stop := by
  constructor
  · refine ⟨fun h => by simp [range,cursor,h], fun mode => ⟨record d 2,
      ⟨?_,?_,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rfl⟩,rfl,⟨d.field,false,some ⟨2,0⟩,0⟩,?_,rfl⟩⟩
    · simp [range,cursor,mode]
    · simp [range,cursor,memory,mode]
    · simp [record]
  · refine ⟨fun h => by simp [range,cursor,h], fun mode => ⟨record d 3,
      ⟨?_,?_,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rfl⟩,rfl,⟨d.field,false,some ⟨3,0⟩,0⟩,?_,rfl⟩⟩
    · simp [range,cursor,mode]
    · simp [range,cursor,memory,mode]
    · simp [record]

theorem live : Live (memory d e) (range d e).owner :=
  ⟨by change 1 ≠ 0; decide,by change 0 < 4; decide,⟨array d,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem input : Inputs (range d e) (memory d e) (data d e) := by
  refine ⟨live d e,(roots d e).1,(roots d e).2,rfl,?_,?_,?_⟩
  · cases e <;> simp only [data,List.mem_cons,List.not_mem_nil,or_false]
    · simp
    · intro x hx
      rcases hx with rfl|rfl|rfl <;> cases d.kind <;> simp [Search.Scalar.fits,key]
    · intro x hx
      subst x
      cases d.kind <;> simp [Search.Scalar.fits]
  · cases e <;> simp [data]
  · change 6 + (2 + d.mode.extra (3*(data d e).length + 1)) ≤ 2^31
    cases e <;> cases d.mode <;> simp [data,Search.Mode.extra]

theorem prepared : Suffix (range d e) (memory d e) 1 (data d e) (ptr d 1) := by
  refine ⟨⟨(live d e).span (Nat.le_add_right _ _) (range d e).endBound,
    (roots d e).1,(roots d e).2,
    ⟨by change 2 ≠ 0; decide,rfl,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rfl⟩,
    ptr d (range d e).last,by change 3 ≠ 0; decide,rfl,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rfl⟩,rfl,?_⟩
  intro j x atIndex
  refine ⟨array d,by change 1 ≠ 0; decide,rfl,?_,rfl,rfl,rfl,?_,?_,rfl⟩
  · have lt := (List.getElem?_eq_some_iff.mp atIndex).choose
    change 1+j < 4
    cases e <;> simp [data] at lt <;> omega
  · have lt := (List.getElem?_eq_some_iff.mp atIndex).choose
    have short : j < 3 := by cases e <;> simp [data] at lt <;> omega
    have cases' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases cases' with rfl|rfl|rfl <;> cases e <;> simp [data] at atIndex
    all_goals subst x; rfl
  · unfold Dict.elem
    cases d.kind <;> trivial

variable (t : Library.Search.Scalar) (r : Library.Search.Mode)

theorem contract {p : Program} (link : Header.Linked Pair.a p) : Spec p (dict t r) :=
  (linked t r link).implementation

theorem instanceCall {γ : Iris.GName} {k : Code} {vs : Stack} (phase : Object.Ordinary k) :
    call γ Pair.a (range (dict t r) e) (memory (dict t r) e) (data (dict t r) e) k vs :=
  (accepted t r).implementation.count _ _ (input _ _) phase

def start (t : Library.Search.Scalar) (r : Library.Search.Mode) (e : Example) :=
  let d := dict t r
  let w := range d e
  State.live [.invoke (Dict.info d.sites.result .int) (selected t r).key [0,1,2]]
    [.num w.key,.loc w.stop.loc,.loc w.it.loc] (memory d e)

def answer : Example → Nat
  | .empty | .absent => 0
  | .duplicate => 2

def cost (r : Library.Search.Mode) (e : Example) : Nat :=
  match r,e with
  | .raw,_ => 2
  | .object,.empty => 3
  | .object,.duplicate => 12
  | .object,.absent => 6

theorem counts : (data (dict t r) e).count (range (dict t r) e).key = answer e ∧
    (dict t r).slots (data (dict t r) e).length = cost r e := by
  cases e <;> cases t <;> cases r <;> exact ⟨rfl,rfl⟩

/-- In addition to the framed rule, exhibit a machine path and a
common endpoint for *all* steps from the actual selected invocation.
The empty continuation ends at the caller's return cut. -/
theorem witness :
    ∃ out, Changes (memory (dict t r) e) out (cost r e) (· = 2) ∧
      To Pair.a (start t r e) (.live [] [.num (answer e)] out) ∧
      RollbackTrace.Walk Pair.a .all (start t r e) [] (.live [] [.num (answer e)] out) := by
  let d := dict t r
  let w := range d e
  have h := accepted t r
  obtain ⟨mid,finish,path⟩ := h.provider.invoke (info := Dict.info d.sites.result .int)
    (order := [0,1,2]) (k := []) (vs := [])
    (stack := [.num w.key,.loc w.stop.loc,.loc w.it.loc]) h (prepared d e)
    (input d e).small (input d e).room (fun _ _ => rfl) rfl
  unfold start
  rw [(exactSelection t r).1]
  rw [(counts e t r).1,(counts e t r).2] at path
  have ch := finish.change.trans (Changes.holes mid (cost r e) _)
  rw [Nat.zero_add] at ch
  exact ⟨_,ch,path,LifetimeComposition.progress path⟩

#print axioms contract
#print axioms instanceCall
#print axioms witness
end Theseus.Tests.CountRuns
