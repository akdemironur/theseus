import Theseus.Library.Reverse.ClientLayout

/-! Statement rules for framed reverse clients with a named array and
an unrelated scalar. The proof state is the array contents. Source positions
belong to the syntax checks, while read permissions come from the WP. -/

noncomputable section
namespace Theseus.Library.Reverse.Client
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

/-- Each leaf checks a literal against an indexed read. -/
inductive Check where
  | cell (column index : Nat) (value : Int)
  | either (column : Nat) (left right : Check)

def Check.valid (xs : List Int) : Check → Prop
  | .cell _ i x => i ≤ 2147483647 ∧ Fits x ∧ xs[i]? = some x
  | .either _ a b => a.valid xs ∧ b.valid xs

def Check.expr (d : Layout) (line n : Nat) : Check → Expr
  | .cell col i x =>
    .binary ⟨.bool,.prvalue,d.loc line col⟩ "!="
      (read d.id (d.loc line col) (d.loc line (col+2)) n i)
      (atom (d.loc line (col+8)) x)
  | .either col a b =>
    .binary ⟨.bool,.prvalue,d.loc line col⟩ "||" (a.expr d line n) (b.expr d line n)

inductive Action where
  | reverse (line offset count : Nat)
  | check (line col : Nat) (test : Check) (fail : Int)

def Action.stmt (d : Layout) (fn : String) (n : Nat) : Action → Stmt
  | .reverse line offset count => call d.id fn d.loc line n offset count
  | .check line col test fail =>
    .branch (test.expr d line n) (.block [.ret (some (atom (d.loc line col) fail))]) .skip

def statements (d : Layout) (fn : String) (n : Nat) (actions : List Action) :=
  actions.map (Action.stmt d fn n) ++ [.ret (some d.frameRead)]

def expense : List Action → Nat
  | [] => 0
  | .reverse _ _ n :: rest => cost n + expense rest
  | .check .. :: rest => expense rest

def Entry (p : Program) (d : Layout) (fn : String) (xs : List Int) (answer : Int)
    (actions : List Action) : Prop :=
  initial p = .live [.exec (.block
    (d.declarations xs answer ++ statements d fn xs.length actions)), .endCall "main" .int] [] {}

def retained (γ : GName) (d : Layout) (n : Nat) (answer : Int) :=
  iprop(owner γ (home d.id) .auto .int n ∗
    owner γ d.frameBlock .auto .int 1 ∗ slice γ ⟨d.frameBlock,0⟩ 0 [answer])

def Script (p : Program) (d : Layout) (fn : String) (xs : List Int) (answer : Int)
    (actions : List Action) : Prop :=
  ∀ γ m, Buffer m d.id (home d.id) xs.length → Footprint m [d.frameBlock, home d.id] →
    m.lookup d.frame = .ok (.loc ⟨d.frameBlock,0⟩) →
    xs.length ≤ 2147483647 → m.blocks.size + expense actions ≤ 2^31 →
    iprop(heap γ m ∗ slice γ ⟨home d.id,0⟩ 0 xs ∗ retained γ d xs.length answer ⊢
      wp p (.live (code (statements d fn xs.length actions)) [] m) [] (result answer))

variable {p : Program} {m : Memory} {d : Layout} {fn : String} {left xs right : List Int}
  {answer fail : Int} {line col : Nat} {actions : List Action} {test : Check} {γ : GName}

theorem Check.evaluate (view : Buffer m d.id (home d.id) xs.length) (ok : test.valid xs) :
    heap γ m ∗ slice γ ⟨home d.id,0⟩ 0 xs ⊢
      ⌜Eval p (test.expr d line xs.length) m (.num 0) m⌝ := by
  induction test with
  | cell col i x =>
    obtain ⟨fit,bound,atIndex⟩ := ok
    have load := slice.lookup (γ := γ) (m := m) (a := ⟨home d.id,0⟩) (g := 0) atIndex
    simp only [advance,Nat.zero_add] at load
    iintro H
    ihave %slot := load $$ H
    obtain ⟨b,h⟩ := slot
    ipureintro
    exact view.neq_false fit bound h
  | either col a b ha hb =>
    iintro H
    ihave %first := ha ok.1 $$ H
    ihave %last := hb ok.2 $$ H
    ipureintro
    exact both_false first last

theorem Script.check (ok : test.valid xs) (rest : Script p d fn xs answer actions) :
    Script p d fn xs answer (.check line col test fail :: actions) := by
  intro γ m view scope lookup fit room
  iintro ⟨W,H,F⟩
  ihave %safe := Check.evaluate (p := p) (line := line) view ok $$ [$W $H]
  have path := skip_failure (e := .block [.ret (some (atom (d.loc line col) fail))])
    safe (code (statements d fn xs.length actions)) []
  have proof := path.wp (rest γ m view scope lookup fit room)
  simp only [code,statements,List.map_cons,List.cons_append,Action.stmt] at proof ⊢
  iapply proof $$ [$W $H $F]

theorem Script.reverse (spec : Spec p fn)
    (rest : Script p d fn (left ++ xs.reverse ++ right) answer actions) :
    Script p d fn (left ++ xs ++ right) answer (.reverse line left.length xs.length :: actions) := by
  intro γ m view scope lookup fit room
  rw [expense] at room
  refine invoke (left := left) (xs := xs) (right := right) spec view rfl fit (by omega) ?_
  intro out call
  obtain ⟨b,hb,_⟩ := view.block
  have size : (left ++ xs.reverse ++ right).length = (left ++ xs ++ right).length := by simp
  have next := rest γ out
  rw [size] at next
  exact next (view.restored call) (scope.restored call ⟨b,hb⟩)
    (by simpa [Memory.lookup,call.scopes] using lookup) fit (by rw [call.size]; omega)

theorem Script.returnFrame : Script p d fn xs answer [] := by
  intro γ m _ scope lookup _ _
  unfold retained
  simp only [statements,List.map_nil,List.nil_append]
  iintro ⟨W,H,A,B,X⟩
  have load := slice.lookup (γ := γ) (m := m) (a := ⟨d.frameBlock,0⟩) (g := 0)
    (xs := [answer]) (i := 0) (x := answer) rfl
  ihave %slot := load $$ [$W $X]
  obtain ⟨b,hb⟩ := slot
  have val : Eval p d.frameRead m (.num answer) m :=
    Indexed.eval_read (Eval.var lookup) hb (by intro eq; cases eq)
  iapply finish (objects := [(d.frameBlock,[answer]),(home d.id,xs)]) scope val
  simp only [issued]
  iframe

theorem Script.verify (entry : Entry p d fn xs answer actions)
    (distinct : d.id ≠ d.frame) (positive : 0 < xs.length) (fit : xs.length ≤ 2147483647)
    (room : 3 + expense actions ≤ 2^31) (values : ∀ z ∈ xs, Fits z) (bounded : Fits answer)
    (script : Script p d fn xs answer actions) :
    VerifiedMain p (· = answer) (fun _ => False) := by
  let rest := statements d fn xs.length actions
  refine start (xs := xs) (id := d.id) (loc := d.init) (pos := d.item)
    (ss := .seq [.decl ⟨d.frame,.int,false⟩ (atom d.scalar answer)] :: rest)
    entry (by omega) positive values ?_
  intro γ
  apply To.wp (d.frameInit bounded (code rest) [])
  refine BIBase.Entails.trans ?_ wp_update
  have issue := d.frameIssue (γ := γ) (xs := xs) (answer := answer)
  unfold Layout.base at issue
  iintro ⟨W,A,H⟩
  imod issue $$ W with ⟨W,B,X⟩
  imodintro
  iapply script γ _ (d.frameView distinct positive) d.frameScope d.frameLookup fit room
  unfold retained
  iframe

/-- Position map and imported declaration names for the handwritten source. -/
def handwritten (l : Position) : Layout :=
  ⟨"d4","d5",l,l 13 14,fun i => l 13 (if i = 0 then 15 else 14+4*i),l 14 15,l 20 10⟩

end Theseus.Library.Reverse.Client
