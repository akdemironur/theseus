import Theseus.Library.Ring.Scan
import Theseus.Library.Ring.Model

/-! Operational histories for the borrowed view. Commands are open
instruction contexts for the imported operations. Queries, pops and
end reads leave their results on the operand stack. Each complete
visit loads every position and returns the loan before advancing. -/
noncomputable section
namespace Theseus.Library.Ring.Client.Mixed
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

abbrev Op := Model.Op Int
abbrev Sources := Int → Option String

def sources (pick : Sources) (n : Nat) (γ : GName) (R : Assertion) (m : Memory) : Prop :=
  ∀ x id, pick x = some id → ∃ d g, m.lookup id = .ok (.loc d) ∧ (fresh n).site.outside d ∧
    iprop(R ⊢ integer γ d g x ∗ (integer γ d g x -∗ R))

def pushStmt (pick : Sources) (pos : String) (x : Int) : Stmt :=
  match pick x with
  | none => literalPush pos pos "d17" x
  | some id => .eval (push pos pos "d17" id)

def queries : List Query := [.empty,.full,.used,.limit]

def calls (pos : String) (ops : List Query) :=
  ops.map (fun op => Instr.eval (query pos "d17" op))

def answers (n len : Nat) (vs : Stack) (ops : List Query) :=
  ops.foldl (fun stack op => op.answer n len :: stack) vs

def code (pick : Sources) (pos : String) : Op → Code
  | .push x => [.exec (pushStmt pick pos x)]
  | .pop _ => [.eval (pop pos "d17")]
  | .front _ => [.eval (endValue pos .front)]
  | .back _ => [.eval (endValue pos .back)]
  | .iterate _ => [.exec (Scan.scan pos)]
  | .counts .. => calls pos queries

def record (vs : Stack) : Op → Stack
  | .pop x | .front x | .back x => .num x :: vs
  | .counts len n => answers n len vs queries
  | .push _ | .iterate _ => vs

def advance (n : Nat) (xs : List Int) : Op → List Int
  | .push x => Model.window n xs x
  | .pop _ => xs.tail
  | _ => xs

def cost (pick : Sources) (n : Nat) (xs : List Int) : Op → Nat
  | .push x => (if (pick x).isSome then 0 else 1) + pushCost n xs
  | .pop _ => 12
  | .front _ => End.front.cost
  | .back _ => End.back.cost
  | .iterate _ => 7 + (21*xs.length+10)
  | .counts .. => queries.length

def budget (pick : Sources) (n : Nat) : List Int → List Op → Nat
  | _, [] => 0
  | xs, op :: ops => cost pick n xs op + budget pick n (advance n xs op) ops

variable {p : Program} {V : View} {A : Attachment} {I : IteratorView} {L : IteratorLifetime I}
  {m : Memory} {n : Nat} {k : Code} {vs : Stack} {γ : GName} {hist : Logic.Word}
  {Φ : Post} {R : Assertion} {xs ys : List Int} {x : Int} {op : Op} {pick : Sources}

theorem advance_eq (law : Model.Law n xs op ys) : advance n xs op = ys := by
  cases law <;> rfl

theorem ordinaryCode (pick : Sources) (pos : String) (ops : List Op) (h : Object.Ordinary k) :
    Object.Ordinary (ops.flatMap (code pick pos) ++ k) := by
  induction ops with
  | nil => exact h
  | cons op ops ih =>
    rw [List.flatMap_cons,List.append_assoc]
    cases op <;> exact fun _ _ => ih _ _

theorem readCounts (api : Operations p V) (pos : String) (ops : List Query)
    (live : V.live (fresh n).site n m) (name : m.lookup "d17" = .ok (.loc (fresh n).site.loc))
    (phase : Object.Ordinary k) (room : m.blocks.size + ops.length ≤ 2^31)
    (next : ∀ out h, Changes m out ops.length (fun _ => True) →
      iprop(heap γ out ∗ V.own (fresh n).site n γ xs ∗ R ⊢
        wp p (.live k (answers n xs.length vs ops) out) h Φ)) :
    heap γ m ∗ V.own (fresh n).site n γ xs ∗ R ⊢
      wp p (.live (calls pos ops ++ k) vs m) hist Φ := by
  have valid : ∀ qs, Object.Ordinary (calls pos qs ++ k) := by
    intro qs
    induction qs with
    | nil => exact phase
    | cons _ _ ih => exact fun _ _ => ih _ _
  induction ops generalizing m hist vs with
  | nil => exact next m hist (Changes.refl _ _)
  | cons q qs ih =>
    simp only [List.length_cons] at room
    refine ask api q pos γ m _ vs live name (valid qs) (by omega) hist Φ R ?_
    intro mid ev live' step
    have size := step.size
    refine ih live' (by simpa only [Memory.lookup,step.scopes] using name) (by omega) ?_
    intro out h rest
    apply next out h
    rw [List.length_cons,Nat.add_comm]
    exact step.trans rest

theorem insert (api : Operations p V) (recover : Recover V A) (pos : String)
    (args : sources pick n γ R m) (fit : Fits x)
    (held : A.held (fresh n) m) (live : V.live (fresh n).site n m)
    (name : m.lookup "d17" = .ok (.loc (fresh n).site.loc))
    (phase : Object.Ordinary k) (room : m.blocks.size + cost pick n xs (.push x) ≤ 2^31)
    (next : ∀ out h, Changes m out (cost pick n xs (.push x)) (fun _ => True) →
      iprop(heap γ out ∗ V.own (fresh n).site n γ (Model.window n xs x) ∗ R ⊢
        wp p (.live k vs out) h Φ)) :
    heap γ m ∗ V.own (fresh n).site n γ xs ∗ R ⊢
      wp p (.live (.exec (pushStmt pick pos x) :: k) vs m) hist Φ := by
  cases sel : pick x with
  | none =>
    simp only [cost,sel,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at next room
    rw [pushStmt,sel]
    refine pushLiteral api recover held live name phase xs fit (by omega) pos pos hist Φ R ?_
    intro e out ev
    iintro ⟨H,⟨%facts,B⟩,R⟩
    obtain ⟨rfl,rfl,_,_,step⟩ := facts
    dsimp only [resume]
    iapply next out _ (step.widen (fun _ _ => trivial)) $$ [$H $B $R]
  | some id =>
    simp only [cost,sel,Option.isSome_some,↓reduceIte,Nat.zero_add] at next room
    obtain ⟨d,g,lookup,away,loan⟩ := args x id sel
    rw [pushStmt,sel]
    apply To.wp (Segment.one (t := .live (.eval (push pos pos "d17" id) :: .drop :: k) vs m) rfl rfl)
    have call := append (γ := γ) (vs := vs) (g := g) (x := x) (k := .drop :: k)
      api live name lookup away (fun _ _ => phase _ _) xs room pos pos
    iintro ⟨H,B,R⟩
    ihave ⟨T,K⟩ := loan $$ R
    iapply call hist Φ iprop(integer γ d g x -∗ R) ?_ $$ [$H $B $T $K]
    intro e out ev
    dsimp only [View.afterPush]
    iintro ⟨H,⟨%facts,B,T⟩,K⟩
    obtain ⟨rfl,rfl,_,step⟩ := facts
    ihave R := K $$ T
    have drop : To p (.live (.drop :: k) (.unit :: vs) out) (.live k vs out) := Segment.one rfl rfl
    dsimp only [resume]
    iapply drop.wp (next out _ (step.widen (fun _ _ => trivial))) $$ [$H $B $R]

end Theseus.Library.Ring.Client.Mixed
