import Theseus.Library.Catch
import Theseus.Framework.SelectionMode

/-! Client verification at lexical boundaries. A public interface chooses
what a local denotes, the locations that must still be live and the
assertion returned on exit. An operation may change this model and spend
fresh slots. Its public rule must prove both changes for every caller. -/
noncomputable section
namespace Theseus.Framework.Automatic
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Ledger (α : Type) where
  valid : Memory → α → Prop
  support : α → Nat → Prop
  scope : List α → Scope
  resources : GName → List α → Assertion
  blank : scope [] = {}
  unit : ∀ γ, resources γ [] = iprop(emp)
  bound : ∀ {m a j}, valid m a → support a j → j < m.blocks.size
  present : ∀ {m a j}, valid m a → support a j → ∃ b, m.blocks[j]? = some (some b)
  preserve : ∀ {m out a}, valid m a → (∀ j, support a j → out.blocks[j]? = m.blocks[j]?) →
    out.blocks[0]? = some none → out.constantFloor = none → valid out a

variable {α : Type} {L : Ledger α} {p : Program} {m out : Memory} {rest : List Scope}
  {xs ys : List α} {n cost : Nat} {i : Info} {s : Stmt} {ss : List Stmt}
  {x : Int} {γ : GName} {Q : Post}

def Ledger.owns (L : Ledger α) (xs : List α) (j : Nat) := ∃ a ∈ xs, L.support a j

structure Frame (L : Ledger α) (xs : List α) (rest : List Scope) (n : Nat) (m : Memory) : Prop where
  live : ∀ a ∈ xs, L.valid m a
  scopes : m.scopes = L.scope xs :: rest
  zero : m.blocks[0]? = some none
  runtime : m.constantFloor = none
  cover : ∀ j b, m.blocks[j]? = some (some b) → L.owns xs j
  size : m.blocks.size = n

theorem Frame.nz (h : Frame L xs rest n m) : m.blocks.size ≠ 0 :=
  Nat.ne_of_gt (Array.getElem?_eq_some_iff.mp h.zero).choose

theorem Frame.start (L : Ledger α) (rt : (Memory.mk #[none] rest).constantFloor = none) :
    Frame L [] rest 1 ⟨#[none],{} :: rest⟩ := by
  refine ⟨by simp,by rw [L.blank],rfl,rt,?_,rfl⟩
  rintro (_|j) b h <;> simp at h

def endCall : Code := [.endCall "main" .int]

def reclaimed (m : Memory) := ∀ (j : Nat) b, m.blocks[j]? ≠ some (some b)

def Finish (p : Program) (γ : GName) (x : Int) (Q : Post) :=
  ∀ (m : Memory) (w : Word), m.scopes = [{}] → reclaimed m →
    iprop(heap γ m ⊢ wp p (.live (.jump .ret :: endCall) [.num x] m) w Q)

def Complete (p : Program) (x : Int) :=
  ∀ γ Q, Finish p γ x Q → iprop(initialWorld γ (initial p) ⊢ wp p (initial p) [] Q)

theorem Complete.verified (run : Complete p x) :
    VerifiedMain p (· = x) (fun _ => False) := by
  intro γ
  apply run
  intro out events sc _
  have empty : out.actions = [] := by simp [Memory.actions,sc,Memory.interleaveExits]
  apply (Arguments.mainReturn empty).wp
  apply wp_end
  iintro _
  unfold results
  ipureintro
  rfl

inductive End
  | normal
  | catching (id pos : String)

def End.outer : End → List Scope
  | .normal => [{}]
  | .catching .. => [{},{}]

def End.suffix : End → Code
  | .normal => .leave :: endCall
  | .catching id pos => .leave :: .handler (Library.Catch.handler id pos) [] :: .leave :: endCall

theorem End.ordinary (last : End) (ss : List Stmt) :
    Object.Ordinary (ss.map Instr.exec ++ last.suffix) := by
  intro m v
  induction ss with
  | nil => cases last <;> rfl
  | cons _ _ ih => exact ih

def result (L : Ledger α) (ys : List α) (rest : List Scope) (n : Nat)
    (γ : GName) (e : Exit) : Ensures := fun actual out events =>
  iprop(⌜actual = e ∧ events = [] ∧ Frame L ys rest n out⌝ ∗ L.resources γ ys)

def Command (L : Ledger α) (p : Program) (xs : List α) (n : Nat) (s : Stmt)
    (ys : List α) (cost : Nat) :=
  ∀ {m rest} (γ : GName) (k : Code), Frame L xs rest n m → Object.Ordinary k →
    Rule γ p (.live (.exec s :: k) [] m) m (L.resources γ xs) k []
      (result L ys rest (n+cost) γ .fall)

def Expression (L : Ledger α) (p : Program) (xs : List α) (n : Nat) (e : Expr)
    (v : Value) (ys : List α) (cost : Nat) :=
  ∀ {m rest} (γ : GName) (k : Code) (vs : Stack), Frame L xs rest n m → Object.Ordinary k →
    Rule γ p (.live (.eval e :: k) vs m) m (L.resources γ xs) k vs
      (result L ys rest (n+cost) γ (.value v))

def Run (L : Ledger α) (p : Program) (last : End) (xs : List α) (n : Nat)
    (ss : List Stmt) (x : Int) :=
  ∀ γ Q m, Finish p γ x Q → Frame L xs last.outer n m →
    iprop(heap γ m ∗ L.resources γ xs ⊢
      wp p (.live (ss.map Instr.exec ++ last.suffix) [] m) [] Q)

/-- A ledger rule publishes one exit and no events. Its continuation
    receives the updated frame and the resources of exactly that frame. -/
theorem result.use {state : State} {k : Code} {vs : Stack} {exit : Exit} {hist : Word}
    (rule : Rule γ p state m (L.resources γ xs) k vs (result L ys rest n γ exit))
    (next : ∀ out, Frame L ys rest n out →
      iprop(heap γ out ∗ L.resources γ ys ⊢ wp p (resume k vs exit out) hist Q)) :
    heap γ m ∗ L.resources γ xs ⊢ wp p state hist Q := by
  refine rule.use ?_
  intro actual out events
  unfold result
  iintro ⟨W,%facts,A⟩
  obtain ⟨rfl,rfl,after⟩ := facts
  rw [List.append_nil]
  iapply next out after $$ [$W $A]

theorem Run.step {last : End} (line : Command L p xs n s ys cost)
    (tail : Run L p last ys (n+cost) ss x) :
    Run L p last xs n (s::ss) x := by
  intro γ Q m finish before
  exact result.use (line γ _ before (last.ordinary ss)) (fun out after => tail γ Q out finish after)

/-- Finish an expression with a silent suffix. It can inspect the
    returned frame, but must leave its ledger, cost and resources intact. -/
theorem Expression.finishWith {e : Expr} {v : Value} {k : Code} {vs : Stack}
    (eval : Expression L p xs n e v ys cost) (exit : Exit) (K : Code) (stack : Stack)
    (h : Frame L xs rest n m) (ordinary : Object.Ordinary K)
    (suffix : ∀ out, Frame L ys rest (n+cost) out →
      iprop(heap γ out ∗ L.resources γ ys ⊢
        ⌜To p (.live K (v :: stack) out) (resume k vs exit out)⌝)) :
    Rule γ p (.live (.eval e :: K) stack m) m (L.resources γ xs) k vs
      (result L ys rest (n+cost) γ exit) := by
  intro hist post R next
  apply eval γ K stack h ordinary hist post R
  intro actual out events
  unfold result
  iintro ⟨W,⟨%facts,A⟩,F⟩
  obtain ⟨rfl,rfl,after⟩ := facts
  ihave %path := suffix out after $$ [$W $A]
  simp only [resume]
  iapply path.wp (next exit out [])
  unfold result
  iframe W A F
  ipureintro
  exact ⟨rfl,rfl,after⟩

theorem Command.discard {e : Expr} {v : Value}
    (eval : Expression L p xs n e v ys cost) :
    Command L p xs n (.eval e) ys cost := by
  intro m rest γ k ok ordinary h Q R next
  have start : To p (.live (.exec (.eval e) :: k) [] m)
      (.live (.eval e :: .drop :: k) [] m) := Segment.one rfl rfl
  apply start.wp
  refine eval.finishWith .fall (.drop :: k) [] ok (fun _ _ => ordinary _ _) ?_ h Q R next
  intro out _
  iintro _
  ipureintro
  exact Segment.one rfl rfl

def Entry (p : Program) (ss : List Stmt) :=
  initial p = .live [.exec (.block ss),.endCall "main" .int] [] {}

theorem start {last : End} (body : Run L p last [] 1 ss x) (finish : Finish p γ x Q)
    (rt : (Memory.mk #[none] last.outer).constantFloor = none) :
    initialWorld γ (.live [] [] {}) ⊢ wp p
      (.live (ss.map Instr.exec ++ last.suffix) [] ⟨#[none],{}::last.outer⟩) [] Q := by
  let m : Memory := ⟨#[none],{}::last.outer⟩
  have first : heap γ {} ⊢ heap γ m := heap.transport (fun _ _ h => h) rt
  have run := body γ Q m finish (Frame.start L rt)
  rw [L.unit] at run
  refine (of_scalar.trans first).trans ?_
  iintro W
  iapply run
  iframe

theorem Run.normal (L : Ledger α) (entry : Entry p ss) (body : Run L p .normal [] 1 ss x) :
    Complete p x := by
  intro γ Q finish
  unfold Entry at entry
  rw [entry]
  apply To.wp Arguments.block
  exact start body finish rfl

theorem Run.catching (L : Ledger α) {id pos : String}
    (entry : Entry p [.attempt (.block ss) (Library.Catch.handler id pos)])
    (body : Run L p (.catching id pos) [] 1 ss x) : Complete p x := by
  intro γ Q finish
  unfold Entry at entry
  rw [entry]
  apply To.wp Arguments.block
  apply To.wp Arguments.attempt
  apply To.wp Arguments.block
  exact start body finish rfl

end Theseus.Framework.Automatic
