import Theseus.Framework.Revalidate
import Theseus.Logic.ManyRules
import Theseus.Logic.WP
import Theseus.Logic.Rules

/-! Static specialization of selected control transfers. The residual has
    no declaration table, lookup procedure, concrete argument values,
    caller code, store or postcondition. The bound counts selected sites,
    not steps of the C++ program. -/
namespace Theseus.Framework.Residual
open Logic Revalidate CoreLife

inductive Form where
  | loop | branch | block | skip | returning | evaluating

structure Site where
  key : String
  position : Nat
  path : List Nat
  form : Form

inductive Row where
  | test (condition : Expr) (yes no : Code)
  | enter (body : Code)
  | emit (code : Code)

def Row.run (k : Code) (vs : Stack) (m : Memory) : Row → State
  | .test t yes no => .live (.eval t :: .choose t.info yes no :: k) vs m
  | .enter body => .live (body ++ .leave :: k) vs m.enter
  | .emit code => .live (code ++ k) vs m

def lower : Form → Stmt → Option Row
  | .loop, .loop t body inc true => some (.test t (loopBody t body inc) [])
  | .branch, .branch t a b => some (.test t [.exec a] [.exec b])
  | .block, .block ss => some (.enter (ss.map Instr.exec))
  | .skip, .skip => some (.emit [])
  | .returning, .ret (some e) => some (.emit [.eval e,.jump .ret])
  | .evaluating, .eval e => some (.emit [.eval e,.drop])
  | _, _ => none

def statement (p : Program) (q : Site) : Option Stmt := do
  let f ← focus p q.key q.position q.path
  match f.node with
  | .stmt s => some s
  | .expr _ => none

def selectRow (p : Program) (q : Site) : Option Row :=
  (statement p q).bind (lower q.form)

private def table (p : Program) : List Site → Option (List Row)
  | [] => some []
  | q :: qs => do
    let r ← selectRow p q
    let rs ← table p qs
    return r :: rs

def specialize (p : Program) (qs : List Site) : Option (List Row) :=
  if qs.length ≤ 8 then table p qs else none

/-- Look up the statement at each invocation and use the actual machine. -/
def interpret (p : Program) (qs : List Site) (i : Nat) (k : Code) (vs : Stack) (m : Memory) :=
  ((qs[i]?).bind (statement p)).map fun s => outgoing p (.live (.exec s :: k) vs m)

/-- The only dynamic selection is an index in a finite list. -/
def resumeAt (rs : List Row) (i : Nat) (k : Code) (vs : Stack) (m : Memory) :=
  rs[i]?.map fun row => [row.run k vs m]

variable {p : Program} {qs : List Site} {rs : List Row} {q : Site} {r : Row}
  {i : Nat} {s : Stmt} {k : Code} {vs : Stack} {m : Memory}

theorem selected (root : Lean.Name) (read : statement p q = some s) :
    ∃ sig, ∃ a : Occurrence.At p ⟨root,q.path⟩ q.key sig q.position (.stmt s),
      p.funcs.filter (·.name == q.key) = [a.decl.fn] := by
  cases h : focus p q.key q.position q.path with
  | none => simp [statement,h] at read
  | some f =>
    obtain ⟨a,_,_,unique⟩ := focus_at root h
    cases view : f.node with
    | expr => simp [statement,h,view] at read
    | stmt t =>
      have same : t = s := by simpa [statement,h,view] using read
      subst t
      exact ⟨f.signature,⟨a.decl,a.spelling,a.selected,a.signature,
        a.resolves.trans (congrArg some view)⟩,unique⟩

theorem transition {f : Form} (done : lower f s = some r) (p : Program)
    (k : Code) (vs : Stack) (m : Memory) :
    outgoing p (.live (.exec s :: k) vs m) = [r.run k vs m] ∧
    To p (.live (.exec s :: k) vs m) (r.run k vs m) := by
  unfold lower at done
  split at done <;> cases done <;> exact ⟨rfl,Segment.one rfl rfl⟩

private theorem slots (built : table p qs = some rs) :
    qs.length = rs.length ∧ ∀ i : Nat, (qs[i]?).bind (selectRow p) = rs[i]? := by
  induction qs generalizing rs with
  | nil =>
    cases built
    exact ⟨rfl,by intro i; simp⟩
  | cons q qs ih =>
    cases h : selectRow p q with
    | none => simp [table,h] at built
    | some r =>
      cases g : table p qs with
      | none => simp [table,h,g] at built
      | some rest =>
        have eq : r :: rest = rs := by simpa [table,h,g] using built
        subst rs
        obtain ⟨len,agree⟩ := ih g
        refine ⟨by simp [len],?_⟩
        intro i
        cases i with
        | zero => exact h
        | succ j => exact agree j

theorem complete (built : specialize p qs = some rs) :
    qs.length ≤ 8 ∧ qs.length = rs.length ∧ ∀ i : Nat, (qs[i]?).bind (selectRow p) = rs[i]? := by
  unfold specialize at built
  split at built
  · exact ⟨by assumption,slots built⟩
  · contradiction

theorem atSite (built : specialize p qs = some rs) (atQ : qs[i]? = some q) :
    ∃ s r, statement p q = some s ∧ rs[i]? = some r ∧ lower q.form s = some r := by
  have eq := (complete built).2.2 i
  rw [atQ,Option.bind_some] at eq
  have lt := (List.getElem?_eq_some_iff.mp atQ).choose
  rw [(complete built).2.1] at lt
  rw [List.getElem?_eq_getElem lt] at eq
  obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp eq
  exact ⟨s,rs[i],hs,List.getElem?_eq_getElem lt,h⟩

theorem sound (built : specialize p qs = some rs)
    (i : Nat) (k : Code) (vs : Stack) (m : Memory) :
    interpret p qs i k vs m = resumeAt rs i k vs m := by
  unfold interpret resumeAt
  cases atQ : qs[i]? with
  | none =>
    rw [← (complete built).2.2 i,atQ]
    rfl
  | some q =>
    obtain ⟨s,r,hs,hr,h⟩ := atSite built atQ
    simp [hs,hr,(transition h p k vs m).1]

/-- A known row in a checked table has a unique source entry. -/
theorem unfoldRow (built : specialize p qs = some rs) (atQ : qs[i]? = some q)
    (src : statement p q = some s) (entry : rs[i]? = some r) :
    lower q.form s = some r := by
  have eq := (complete built).2.2 i
  simpa only [atQ,Option.bind_some,selectRow,src,entry] using eq

noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)

variable {P : Logic.Assertion} {hist : Word} {post : Post}

theorem applyRow (built : specialize p qs = some rs) (atQ : qs[i]? = some q)
    (src : statement p q = some s) (entry : rs[i]? = some r)
    (caller : P ⊢ wp p (r.run k vs m) hist post) :
    P ⊢ wp p (.live (.exec s :: k) vs m) hist post :=
  (transition (unfoldRow built atQ src entry) p k vs m).2.wp caller

/-- The condition may itself modify memory. Both continuations are fixed
    by the selected statement. The caller supplies a checked evaluation
    covering all schedules, including the actual value and outgoing store. -/
theorem applyGuard {t : Expr} {yes no : Code} {v : Value} {b : Bool} {out : Memory}
    (built : specialize p qs = some rs) (atQ : qs[i]? = some q)
    (src : statement p q = some s) (entry : rs[i]? = some (.test t yes no))
    (evaluated : Eval p t m v out) (decision : truth v = .ok b)
    (caller : P ⊢ wp p (.live ((if b then yes else no) ++ k) vs out) hist post) :
    P ⊢ wp p (.live (.exec s :: k) vs m) hist post := by
  apply applyRow built atQ src entry
  exact (evaluated (.choose t.info yes no :: k) vs).wp ((To.choose decision).wp caller)

end
end Theseus.Framework.Residual
