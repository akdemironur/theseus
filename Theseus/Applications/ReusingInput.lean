import Theseus.Applications.MiniInput
import Theseus.Applications.Reusing

/-! Parameters of the two-failure recovery family. This adapter is charged
to the application. Extraction proposes witnesses for the entry precondition.
The caller still has to prove exact equality with the whole definition. -/
namespace Theseus.Applications.Reusing
open Framework Framework.Part Library Library.Mini Library.Mini.Caller MiniInput Logic

structure Request where
  file : File
  args : Input

def number (s : Stmt) (path : List Nat := [1]) : Query Nat := do
  let e ← descend (← expression s) path
  let .lit i n := e | throw [e.info.atLoc,"expected an integer literal"]
  if n < 0 then throw [i.atLoc,"expected a nonnegative argument"]
  return n.toNat

def inspect (p : Program) : Query Request := do
  let ss ← block (← definition p "main").fn.body
  let localIds ← readLocals ss
  let count :: copying :: _ :: credit :: moving :: _ :: push :: move :: rest := ss.drop 7
    | throw ["expected two attempts, then an append and a reserve"]
  let .attempt (.block (call :: _)) _ := copying
    | throw [statementSite copying,"expected a reservation inside a try block"]
  let .ret _ :: rev := rest.reverse | throw ["expected a final observation"]
  let which ← number push [1,1]
  if which > 1 then throw [statementSite push,"element index must be zero or one"]
  let n ← number credit
  if n == 0 then throw [statementSite credit,"the table must be allocated before move rollback"]
  let args : Input := ⟨localIds.x,localIds.y,which == 1,← number count,n-1,
    ← number call,← number move,← rev.reverse.mapM (fun s => number s)⟩
  let file ← readFile localIds (← handler copying) (← handler moving) (script · args) ss
  return ⟨file,args⟩

private instance (n : Int) : Decidable (Fits n) := by unfold Fits; infer_instance

def accepts (req : Request) : Bool :=
  let g := req.file
  let a := req.args
  decide [g.plan,g.vector,g.lhs,g.rhs,g.keep,g.copyCode,g.moveCode].Nodup &&
    decide (Fits a.x ∧ Fits a.y ∧ Fits (2*a.y) ∧ Fits (a.x+2*a.y) ∧ Fits a.answer) &&
    decide (a.copies < 2 ∧ a.placeholders < 2) &&
    decide (2 < a.request ∧ a.request ≤ limit) &&
    decide (4 < a.capacity ∧ a.capacity ≤ limit) &&
    a.noOps.all (fun n => decide (n ≤ a.capacity)) &&
    decide (512 + 2*a.noOps.length ≤ 2^31)

theorem valid {req : Request} (ok : accepts req = true) : Valid req.file req.args := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨distinct,fit⟩,size⟩,small⟩,large⟩,requests⟩,room⟩ := ok
  exact ⟨distinct,fit,size,small,large,requests,room⟩

theorem checked {p : Program} {c : Views} {z : Int} (spec : Spec p c) (req : Request)
    (entry : Caller.Entry p req.file req.args) (ok : accepts req = true) (answer : req.args.answer = z) :
    VerifiedMain p (· = z) (fun _ => False) := by
  subst z
  exact verify entry (valid ok) spec

end Theseus.Applications.Reusing
