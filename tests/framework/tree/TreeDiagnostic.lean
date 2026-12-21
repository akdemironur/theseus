import TreeShared
import TreeWitness
import TreeLink

/-! One input cell makes row 8 a child of two nodes. The traversal
counts it twice. The mutated array remains a live array, so the relevant
failure is the tree representation at the call boundary. -/
namespace Theseus.Tests.TreeDiagnostic
open Framework Framework.Tree Logic TreeInput

def alternate := cpp_select% (definition shared "main")
def before : Occurrence := ⟨``TreeCaller.main,[0,0,0,6]⟩
def after : Occurrence := ⟨``alternate,[0,0,0,6]⟩

theorem location :
    (Occurrence.Node.stmt TreeCaller.main.fn.body).atPath before.path =
      some (.expr (.lit ⟨.int,.prvalue,"tests/framework/tree/tree.cpp:4:35"⟩ 0)) ∧
    (Occurrence.Node.stmt alternate.fn.body).atPath after.path =
      some (.expr (.lit ⟨.int,.prvalue,"tests/framework/tree/shared.cpp:4:35"⟩ 8)) :=
  ⟨rfl,rfl⟩

theorem stillLinked : Header.Linked library shared := by
  constructor <;> first | rfl | decide

def bad := ([4,0,0,0,6,8,8,0,0,0] : List Int)

/-- Project the actual array literals. Unknown initializers stay unknown. -/
def cells : Stmt → Option (List Int)
  | .block (.seq [.arrayDecl _ (.initList _ es)] :: _) =>
      es.mapM fun e => match e with
        | .lit _ v => some v
        | _ => none
  | _ => none

theorem inputs :
    cells TreeCaller.main.fn.body = some (entry TreeCaller.exampleTree) ∧
    cells alternate.fn.body = some bad := ⟨rfl,rfl⟩

theorem change : bad = (entry TreeCaller.exampleTree).set 6 8 ∧
    bad.set 6 0 = entry TreeCaller.exampleTree := ⟨rfl,rfl⟩

theorem zero {t : Shape} (h : t.count = 0) : t = .empty := by
  cases t
  · rfl
  · simp [Shape.count] at h

theorem invalid (t : Shape) : ¬input t bad := by
  rintro ⟨eq,_⟩
  have n : t.count = 3 := by
    have size := (extent t).1
    rw [← eq] at size
    change 10 = _ at size
    omega
  have links : t.rows 4 = [6,8,8,0,0,0] := by
    have tail := congrArg (List.drop 4) eq.symm
    rw [entry,table,capacity,n] at tail
    exact tail
  cases t with
  | empty => contradiction
  | fork l r =>
    rw [Shape.rows] at links
    obtain ⟨left,rest⟩ := List.cons.inj links
    obtain ⟨right,tail⟩ := List.cons.inj rest
    cases l with
    | empty => contradiction
    | fork a b =>
      cases r with
      | empty => simp [Shape.root] at right
      | fork c d =>
        simp only [Shape.count] at n
        rw [zero (show a.count = 0 by omega),zero (show b.count = 0 by omega)] at tail
        simp [Shape.rows,Shape.root] at tail

theorem pending : search 2 = none ∧ search 3 = some 2 := ⟨rfl,rfl⟩

theorem badRank :
    Edge [leafTask] [nullTask,nullTask] ∧
    ¬weighted 1 [nullTask,nullTask] < weighted 1 [leafTask] :=
  ⟨.visit,by decide⟩

theorem empty : entry .empty = [0] ∧ result .empty = [0] ∧ rank (Tree.initial .empty) = 1 :=
  ⟨rfl,rfl,rfl⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem repeated : OutcomeOf shared (.normal 4) :=
  Library.Execution.witness 1800 (by decide +kernel)

theorem mismatch :
    ¬VerifiedMain shared (· = 3) (fun _ => False) ∧
    ¬VerifiedMain program (· = 4) (fun _ => False) := by
  constructor
  · intro bad
    cases Outcome.normal.inj (bad.only repeated)
  · intro bad
    cases Outcome.normal.inj (bad.only TreeWitness.path)

theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal 3 :=
  ⟨TreeLink.only,fun h => h.symm ▸ TreeWitness.path⟩

#print axioms invalid
#print axioms mismatch
#print axioms exactResult
end Theseus.Tests.TreeDiagnostic
