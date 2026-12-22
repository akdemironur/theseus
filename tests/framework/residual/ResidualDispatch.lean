import ResidualOperations
import Theseus.Framework.ResidualLink
import Theseus.Library.Queue.Calls

/-! A checked selector drives symbolic execution in any linked caller.
    The two drivers supply the same observations on the header's eight
    sites. Proofs of writes and return unwind remain ordinary segments. -/
namespace ResidualCases
open Theseus Framework Framework.Residual Logic

variable {h p : Program} {qs : List Residual.Site} {root : Lean.Name}

/-- A direct selector over a library remains a valid interpreter for
    the same fixed queries in any literal-prefix link. No residual table
    is needed for the direct argument. -/
theorem linkedDirect (link : Header.Linked h p)
    (accepted : qs.all (fun q => (selectRow h q).isSome) = true) :
    Correct root p qs (interpret h qs) := by
  have present (q) (mem : q ∈ qs) :
      ∃ s r, statement h q = some s ∧ lower q.form s = some r := by
    obtain ⟨r,ok⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp accepted q mem)
    obtain ⟨s,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨s,r,read,ok⟩
  have same : interpret h qs = interpret p qs := by
    funext i k vs m
    unfold interpret
    cases site : qs[i]? with
    | none => exact Eq.refl (none : Option (List State))
    | some q =>
      obtain ⟨s,r,read,ok⟩ := present q (List.mem_of_getElem? site)
      simp [read,linkedStatement link read,(transition ok h k vs m).1,(transition ok p k vs m).1]
  rw [same]
  apply direct
  refine List.all_eq_true.mpr ?_
  intro q mem
  obtain ⟨s,r,read,ok⟩ := present q mem
  simp [selectRow,linkedStatement link read,ok]

/-- The operational part of Correct. State it separately so that the
    specialized proof need never mention interpret, even in its type.
    It retains an actual read and the all-choice execution at each slot. -/
def Realizes (p : Program) (qs : List Residual.Site) (run : Procedure) : Prop :=
  ∀ i q, qs[i]? = some q → ∀ s, statement p q = some s →
  ∀ k vs m, ∃ t, run i k vs m = some [t] ∧ To p (.live (.exec s :: k) vs m) t

theorem interpreterDriver (origin : Lean.Name) (link : Header.Linked h p)
    (accepted : qs.all (fun q => (selectRow h q).isSome) = true) :
    Realizes p qs (interpret h qs) := by
  intro i q slot s src k vs m
  obtain ⟨_,read,_,go⟩ := (linkedDirect (root := origin) link accepted).2 i q slot
  obtain rfl := Option.some.inj (read.symm.trans src)
  obtain ⟨t,answer,path,_⟩ := go k vs m
  exact ⟨t,answer,path⟩

theorem residualDriver {rs : List Row} (ok : specialize p qs = some rs) :
    Realizes p qs (resumeAt rs) := by
  intro i q slot s src k vs m
  obtain ⟨_,r,read,atR,shape⟩ := atSite ok slot
  obtain rfl := Option.some.inj (read.symm.trans src)
  exact ⟨_,by simp [resumeAt,atR],(transition shape p k vs m).2⟩

/-- An exact result at a source site and its certified all-choice meaning
    yield a symbolic segment without evaluating the interpreter again. -/
def Emits (p : Program) (s : Stmt) (r : Row) : Prop :=
  ∀ k vs m, To p (.live (.exec s :: k) vs m) (r.run k vs m)

def Returns (run : Procedure) (i : Nat) (r : Row) : Prop :=
  ∀ k vs m, run i k vs m = some [r.run k vs m]

theorem emit {run : Procedure} {i : Nat} {q : Residual.Site} {s : Stmt} {r : Row}
    (link : Header.Linked h p) (ok : Realizes p qs run) (atQ : qs[i]? = some q)
    (source : statement h q = some s) (row : Returns run i r) : Emits p s r := by
  intro k vs m
  obtain ⟨t,answer,path⟩ := ok i q atQ s (linkedStatement link source) k vs m
  have point := (List.cons.inj (Option.some.inj (answer.symm.trans (row k vs m)))).1
  exact point ▸ path

namespace QueueTable
open Library Library.Queue

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def refused (no : String) := Stmt.block [Source.retBool no 0]
def test (e : Expr) (no : String) := Row.test e [.exec (refused no)] [.exec .skip]
def failAt (no : String) := Row.enter [.exec (Source.retBool no 0)]
def returnAt (yes : String) :=
  Row.emit [.eval (.lit (Source.info yes .prvalue .bool) 1),.jump .ret]

structure Quartet (run : Procedure) (i : Nat) (e : Expr) (no yes : String) : Prop where
  guard : Returns run i (test e no)
  early : Returns run (i+1) (failAt no)
  pass : Returns run (i+2) (.emit [])
  done : Returns run (i+3) (returnAt yes)

structure Edges (p : Program) (e : Expr) (no yes : String) : Prop where
  guard : Emits p (Source.reject e no) (test e no)
  early : Emits p (refused no) (failAt no)
  pass : Emits p .skip (.emit [])
  done : Emits p (Source.retBool yes 1) (returnAt yes)

/-- Tie every ordinal to its exact method, statement path, role and
    source. Even the two identical skip rows have distinct origins. -/
theorem quartet {run : Procedure} {i pos last : Nat} {key no yes : String} {e : Expr}
    (link : Header.Linked library p) (ok : Realizes p queueSites run)
    (rows : Quartet run i e no yes)
    (q0 : queueSites[i]? = some ⟨key,pos,[0,0],.branch⟩)
    (q1 : queueSites[i+1]? = some ⟨key,pos,[0,0,1],.block⟩)
    (q2 : queueSites[i+2]? = some ⟨key,pos,[0,0,2],.skip⟩)
    (q3 : queueSites[i+3]? = some ⟨key,pos,[0,last],.returning⟩)
    (s0 : statement library ⟨key,pos,[0,0],.branch⟩ = some (Source.reject e no))
    (s1 : statement library ⟨key,pos,[0,0,1],.block⟩ = some (refused no))
    (s2 : statement library ⟨key,pos,[0,0,2],.skip⟩ = some .skip)
    (s3 : statement library ⟨key,pos,[0,last],.returning⟩ = some (Source.retBool yes 1)) :
    Edges p e no yes :=
  ⟨emit link ok q0 s0 rows.guard, emit link ok q1 s1 rows.early,
   emit link ok q2 s2 rows.pass, emit link ok q3 s3 rows.done⟩

structure Controls (p : Program) : Prop where
  push : Edges p Source.full "14:35" "17:12"
  pop : Edges p Source.empty "21:28" "25:12"

theorem controls {run : Procedure} (link : Header.Linked library p)
    (ok : Realizes p queueSites run)
    (push : Quartet run 0 Source.full "14:35" "17:12")
    (pop : Quartet run 4 Source.empty "21:28" "25:12") : Controls p :=
  ⟨quartet (key := pushName) (pos := 1) (last := 3) link ok push rfl rfl rfl rfl rfl rfl rfl rfl,
   quartet (key := popName) (pos := 2) (last := 4) link ok pop rfl rfl rfl rfl rfl rfl rfl rfl⟩

local macro "dispatch" route:term:arg : tactic =>
  `(tactic| (
    intro p link
    refine controls link ($route link) ?_ ?_
    all_goals constructor <;> intro k vs m <;> rfl))

theorem directControls : ∀ {p}, Header.Linked library p → Controls p := by
  cpp_count_terms => dispatch (fun link => interpreterDriver ``library link rfl)

theorem normalizedControls : ∀ {p}, Header.Linked library p → Controls p := by
  cpp_share_terms => dispatch (fun link => interpreterDriver ``library link rfl)

theorem compiledControls : ∀ {p}, Header.Linked library p → Controls p := by
  cpp_count_terms => dispatch (fun link => residualDriver (linkedRows link queueBuilt))

end QueueTable
end ResidualCases
