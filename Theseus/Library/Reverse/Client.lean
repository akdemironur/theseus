import Theseus.Library.Reverse.ClientCleanup

/-! Open caller for examples/library/reverse.cpp. The two checks between
and after calls read the actual slice. The caller also retains an independent
integer, whose load determines the return value. -/

noncomputable section
namespace Theseus.Library.Reverse.Client
open Logic Logic.Indexed Logic.Indexed.Automatic Iris Iris.BI
local bi (IProp CppGF)

def atCell (l : Position) (line col index : Nat) (x : Int) :=
  Expr.binary ⟨.bool,.prvalue,l line col⟩ "!="
    (read "d4" (l line col) (l line (col+2)) 5 index) (atom (l line (col+8)) x)

def failure (l : Position) (line col : Nat) (test : Expr) (value : Int) :=
  Stmt.branch test (.block [.ret (some (atom (l line col) value))]) .skip

def check (l : Position) (line : Nat) (x y code : Int) :=
  let op := Expr.binary ⟨.bool,.prvalue,l line 7⟩ "||"
  failure l line 54 (op (op (atCell l line 7 1 x) (atCell l line 21 2 20))
    (atCell l line 35 3 y)) code

def frameCheck (l : Position) :=
  failure l 19 38 (.binary ⟨.bool,.prvalue,l 19 7⟩ "||"
    (atCell l 19 7 0 7) (atCell l 19 20 4 9)) 3

def frameRead (l : Position) :=
  Expr.cast ⟨.int,.prvalue,l 20 10⟩ "LValueToRValue" (.var ⟨.int,.lvalue,l 20 10⟩ "d5")

def input : List Int := [7,10,20,30,9]
def main (fn : String) (l : Position) : List Stmt :=
  [Site.statement "d4" (l 13 14) (fun i => l 13 (if i = 0 then 15 else 14+4*i)) input,
   .seq [.decl ⟨"d5",.int,false⟩ (atom (l 14 15) 42)],
   call "d4" fn l 15 5 1 3,
   check l 16 30 10 1,
   call "d4" fn l 17 5 1 3,
   check l 18 10 30 2,
   frameCheck l,
   .ret (some (frameRead l))]

def base := (site "d4").after input
def frameSite : Site :=
  ⟨"d5",base.blocks,{names := [("d4",⟨1,0⟩)], owned := [1]},[{}]⟩

def temporary : Block :=
  {storage := .auto, phase := .reserved, localDecl := some "d5", ty := some .int,
   size := 1, fill := .uninit, cells := ∅}

def scalar : Block := { temporary with phase := .live, cells := temporary.cells.insert 0 (.num 42) }
def ready := frameSite.install scalar

variable {p : Program} {m out : Memory} {fn : String} {l : Position} {γ : GName}

theorem frameInit : Exec p (.seq [.decl ⟨"d5",.int,false⟩ (atom (l 14 15) 42)]) base ready := by
  intro k vs
  refine Arguments.seq.trans (Arguments.declLit (mid := frameSite.install temporary)
    (a := ⟨2,0⟩) rfl ?_)
  rw [Site.literal_int _ (by unfold Fits; decide)]
  rfl

theorem frameIssue :
    heap γ base ⊢ |==> (heap γ ready ∗ owner γ 2 .auto .int 1 ∗ slice γ ⟨2,0⟩ 0 [42]) := by
  refine fresh_array (b := scalar) (xs := [42]) rfl ⟨by decide,rfl,rfl,rfl,rfl⟩
    ?_ (frameSite.old scalar) rfl
  rintro (_|i) x hx
  · simp at hx
    subst x
    exact ⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,trivial,rfl⟩
  · simp at hx

theorem frameView : Buffer ready "d4" 1 5 :=
  ⟨by decide,by decide,rfl,⟨Site.result input,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem frameScope : Footprint ready [2,1] := by
  refine ⟨⟨[("d5",⟨2,0⟩), ("d4",⟨1,0⟩)],rfl⟩,?_⟩
  intro k c hc
  have lt : k < 3 := (Array.getElem?_eq_some_iff.mp hc).choose
  have only : k = 1 ∨ k = 2 := by
    by_cases zero : k = 0
    · subst k; cases hc
    · omega
  rcases only with rfl|rfl
  · have eq : some (some (Site.result input)) = some (some c) := hc
    cases Option.some.inj (Option.some.inj eq)
    exact ⟨by simp,rfl,rfl,rfl,rfl,rfl⟩
  · have eq : some (some scalar) = some (some c) := hc
    cases Option.some.inj (Option.some.inj eq)
    exact ⟨by simp,rfl,rfl,rfl,rfl,rfl⟩

variable {ss : List Stmt} {line : Nat} {x y c : Int} {F : Assertion}

theorem runCheck (view : Buffer m "d4" 1 5) (fx : Fits x) (fy : Fits y)
    (next : heap γ m ∗ slice γ ⟨1,0⟩ 0 [7,x,20,y,9] ∗ F ⊢
      wp p (.live (code ss) [] m) [] (result 42)) :
    heap γ m ∗ slice γ ⟨1,0⟩ 0 [7,x,20,y,9] ∗ F ⊢
      wp p (.live (code (check l line x y c :: ss)) [] m) [] (result 42) := by
  refine inspect (i := 1) (x := x) rfl ?_
  intro _ first
  refine inspect (i := 2) (x := 20) rfl ?_
  intro _ middle
  refine inspect (i := 3) (x := y) rfl ?_
  intro _ last
  refine To.wp (skip_failure (both_false (both_false ?_ ?_) ?_) (code ss) []) next
  · exact view.neq_false (by decide) fx first
  · exact view.neq_false (by decide) (by unfold Fits; decide) middle
  · exact view.neq_false (by decide) fy last

theorem runFrameCheck (view : Buffer m "d4" 1 5)
    (next : heap γ m ∗ slice γ ⟨1,0⟩ 0 input ∗ F ⊢
      wp p (.live (code ss) [] m) [] (result 42)) :
    heap γ m ∗ slice γ ⟨1,0⟩ 0 input ∗ F ⊢
      wp p (.live (code (frameCheck l :: ss)) [] m) [] (result 42) := by
  refine inspect (i := 0) (x := 7) rfl ?_
  intro _ first
  refine inspect (i := 4) (x := 9) rfl ?_
  intro _ last
  refine To.wp (skip_failure (both_false ?_ ?_) (code ss) []) next
  · exact view.neq_false (by decide) (by unfold Fits; decide) first
  · exact view.neq_false (by decide) (by unfold Fits; decide) last

def retained (γ : GName) : Assertion := iprop(owner γ 1 .auto .int 5 ∗
  owner γ 2 .auto .int 1 ∗ slice γ ⟨2,0⟩ 0 [42])

theorem returnFrame (scope : Footprint m [2,1]) (names : m.scopes = ready.scopes) :
    heap γ m ∗ slice γ ⟨1,0⟩ 0 input ∗ retained γ ⊢
      wp p (.live (code [.ret (some (frameRead l))]) [] m) [] (result 42) := by
  have lookup : m.lookup "d5" = .ok (.loc ⟨2,0⟩) := by
    rw [Memory.lookup,names]
    rfl
  unfold retained
  iintro ⟨W,H,A,B,X⟩
  have load := slice.lookup (γ := γ) (m := m) (a := ⟨2,0⟩) (g := 0)
    (xs := [42]) (i := 0) (x := 42) rfl
  ihave %slot := load $$ [$W $X]
  obtain ⟨b,hb⟩ := slot
  have val : Eval p (frameRead l) m (.num 42) m :=
    Indexed.eval_read (Eval.var lookup) hb (by intro eq; cases eq)
  iapply finish (objects := [(2,[42]),(1,input)]) scope val
  simp only [issued, show input.length = 5 from rfl]
  iframe

theorem run (spec : Spec p fn) :
    heap γ ready ∗ slice γ ⟨1,0⟩ 0 input ∗ retained γ ⊢
      wp p (.live (code ((main fn l).drop 2)) [] ready) [] (result 42) := by
  refine invoke (left := [7]) (xs := [10,20,30]) (right := [9]) spec frameView rfl
    (by decide) (by decide) ?_
  intro mid first
  have view := frameView.restored first
  have scope := frameScope.restored first ⟨Site.result input,rfl⟩
  refine runCheck view (by unfold Fits; decide) (by unfold Fits; decide) ?_
  have room : mid.blocks.size + cost [30,20,10].length ≤ 2^31 := by
    rw [first.size]
    decide
  refine invoke (left := [7]) (xs := [30,20,10]) (right := [9]) spec view rfl
    (by decide) room ?_
  intro out again
  have finalView := view.restored again
  obtain ⟨b,present,_⟩ := view.block
  have finalScope := scope.restored again ⟨b,present⟩
  refine runCheck finalView (by unfold Fits; decide) (by unfold Fits; decide) ?_
  exact runFrameCheck finalView (returnFrame finalScope (again.scopes.trans first.scopes))

theorem caller (entry : initial p = .live [.exec (.block (main fn l)), .endCall "main" .int] [] {})
    (spec : Spec p fn) : VerifiedMain p (· = 42) (fun _ => False) := by
  refine start (xs := input) (ss := (main fn l).tail) entry (by decide) (by decide) ?_ ?_
  · simp [input,Fits]
  intro γ
  apply To.wp (frameInit (l := l) (code ((main fn l).drop 2)) [])
  refine BIBase.Entails.trans ?_ wp_update
  have issue := frameIssue (γ := γ)
  unfold base at issue
  rw [show input.length = 5 by rfl]
  iintro ⟨W,A,H⟩
  imod issue $$ W with ⟨W,B,X⟩
  imodintro
  iapply run spec
  unfold retained
  iframe

end Theseus.Library.Reverse.Client
