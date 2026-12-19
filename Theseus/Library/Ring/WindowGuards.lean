import Theseus.Library.Ring.ClientGuard

/-! The five source guards use only the public operations. Both
end-element loans are read and returned before either removal. -/
namespace Theseus.Library.Ring.Client.Window

def flag (pos : String) : Info := ⟨.bool,.prvalue,pos⟩
def num (pos : String) (x : Int) : Expr := .lit ⟨.int,.prvalue,pos⟩ x
def three (pos : String) : Expr :=
  .cast ⟨.ulong,.prvalue,pos⟩ "IntegralCast" (num pos 3)

def counts (f : String) (line call arg : Nat) (check total : Query) : Expr :=
  let i := flag (loc f line 7)
  let site := loc f line call
  .binary i "||" (.unary i "!" false (query (loc f line 8) "d17" check))
    (.binary (flag site) "!=" (query site "d17" total) (three (loc f line arg)))

def endpoints (f : String) : Expr :=
  let i := flag (loc f 12 7)
  .binary i "||"
    (.binary i "!=" (endValue (loc f 12 7) .front) (num (loc f 12 26) 20))
    (.binary (flag (loc f 12 32)) "!=" (endValue (loc f 12 32) .back) (num (loc f 12 50) 40))

def removeRest (f : String) : Expr :=
  let i := flag (loc f 14 7)
  .binary i "||"
    (.binary i "!=" (pop (loc f 14 7) "d17") (num (loc f 14 30) 30))
    (.binary (flag (loc f 14 36)) "!=" (pop (loc f 14 36) "d17") (num (loc f 14 59) 40))

def emptied (f : String) : Expr :=
  .unary (flag (loc f 15 7)) "!" false (query (loc f 15 8) "d17" .empty)

def failure (pos : String) (x : Int) : Stmt := .block [.ret (some (num pos x))]
def check (pos : String) (x : Int) (e : Expr) := Stmt.branch e (failure pos x) .skip
def initialGuard (f : String) := check (loc f 6 59) 1 (counts f 6 27 49 .empty .limit)
def fullGuard (f : String) := check (loc f 11 54) 2 (counts f 11 26 44 .full .used)
def endGuard (f : String) := check (loc f 12 61) 3 (endpoints f)
def store (f : String) := Stmt.seq [.decl ⟨"d18",.int,false⟩ (pop (loc f 13 15) "d17")]
def popGuard (f : String) := check (loc f 14 70) 4 (removeRest f)
def finalGuard (f : String) := check (loc f 15 32) 5 (emptied f)
def last (f : String) := Stmt.ret (some (.cast ⟨.int,.prvalue,loc f 16 10⟩ "LValueToRValue"
  (var (loc f 16 10) "d18" .int)))

def afterStore (f : String) := [popGuard f, finalGuard f, last f]
def afterPush (f : String) := fullGuard f :: endGuard f :: store f :: afterStore f
def tail (f : String) := initialGuard f :: (literals f 7 [10,20,30,40] ++ afterPush f)

variable {p : Program} {V : View} {A : Attachment} {I : IteratorView} {L : IteratorLifetime I}

private theorem noRegion {i : Info} {e f : Expr}
    (h : ∀ t, ¬Scalar.Form p e t) :
    Scalar.region? p i "!=" e f = none := by
  cases eq : Scalar.region? p i "!=" e f with
  | none => rfl
  | some t =>
    have form := (Scalar.region_iff.mp eq).2.1
    cases form with
    | binary _ _ left _ => exact (h _ left).elim

private theorem noMethod {i : Info} {name pos id : String} {r : Bool} :
    ∀ t, ¬Scalar.Form p (.call i name [self pos id r]) t := by
  intro t bad
  cases bad with
  | invoke _ _ inner => cases inner

private theorem noEnd {pos : String} {side : End} :
    ∀ t, ¬Scalar.Form p (endValue pos side) t := by
  intro t bad
  cases bad with
  | cast _ _ inner => exact noMethod _ inner

private theorem literal {x : Int} {pos : String} (fit : Logic.Fits x) (m : Memory) :
    Logic.Eval p (num pos x) m (.num x) m := by
  rw [← Logic.Indexed.Automatic.Site.literal_int pos fit]
  exact Logic.Eval.lit

theorem checkCounts (api : Operations p V) (f : String) (line call arg : Nat)
    (first second : Query) (xs : List Int)
    (ok₁ : first.answer 3 xs.length = .num 1)
    (ok₂ : second.answer 3 xs.length = .num 3) :
    Evaluates p V 3 xs xs (counts f line call arg first second) (.num 0) (1+1) := by
  have left := ask (n := 3) (xs := xs) api first (loc f line 8)
  have right := ask (n := 3) (xs := xs) api second (loc f line call)
  rw [ok₁] at left
  rw [ok₂] at right
  refine (left.negate _).disjoin (right.unequal ?_ _ ?_ ?_ ?_) _
  · intro m
    refine Logic.Eval.cast (literal (x := 3) (by unfold Logic.Fits; omega) m) (by decide) ?_
    change castValue m .ulong "IntegralCast" (.num 3) = _
    change Except.ok (convert .ulong 3) = _
    change (Except.ok (.num ((3 : Int) % 2^64)) : Checked Value) = _
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  · cases second <;> rfl
  · cases second <;> rfl
  · cases second <;> exact noRegion noMethod

theorem checkEnds (api : API p V A I L) (f : String) :
    Evaluates p V 3 [20,30,40] [20,30,40] (endpoints f) (.num 0) (18+20) := by
  have front := inspectEnd (n := 3) (xs := [20,30,40]) (x := 20) .front
    (api.borrow .front) (loc f 12 7) rfl
  have back := inspectEnd (n := 3) (xs := [20,30,40]) (x := 40) .back
    (api.borrow .back) (loc f 12 32) rfl
  exact (front.unequal (literal (by unfold Logic.Fits; omega)) _ rfl rfl (noRegion noEnd)).disjoin
    (back.unequal (literal (by unfold Logic.Fits; omega)) _ rfl rfl (noRegion noEnd)) _

theorem checkRest (api : Operations p V) (f : String) :
    Evaluates p V 3 [30,40] [] (removeRest f) (.num 0) (12+12) := by
  have left := takeFirst (n := 3) (x := 30) (xs := [40]) api (loc f 14 7)
  have right := takeFirst (n := 3) (x := 40) (xs := []) api (loc f 14 36)
  exact (left.unequal (literal (by unfold Logic.Fits; omega)) _ rfl rfl (noRegion noMethod)).disjoin
    (right.unequal (literal (by unfold Logic.Fits; omega)) _ rfl rfl (noRegion noMethod)) _

theorem checkEmpty (api : Operations p V) (f : String) :
    Evaluates p V 3 [] [] (emptied f) (.num 0) 1 :=
  (ask (n := 3) (xs := []) api .empty (loc f 15 8)).negate _

end Theseus.Library.Ring.Client.Window
