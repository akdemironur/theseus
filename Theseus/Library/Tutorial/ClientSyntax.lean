import Theseus.Library.Tutorial.Contract

/-! Match only the caller. The path and starting score come from the new
translation unit. The formulas here describe syntax, without evaluating it. -/
namespace Theseus.Library.Tutorial
open Logic

def site (path position : String) (cat : Cat := .prvalue) : Info :=
  ⟨.int,cat,path ++ ":" ++ position⟩

def statements (file : String) (n : Int) : List Stmt :=
  let read := fun pos id => Expr.cast (site file pos) "LValueToRValue"
    (.var (site file pos .lvalue) id)
  [.seq [.decl ⟨"d1",.int,false⟩ (.lit (site file "4:15") n)],
   .seq [.decl ⟨"d2",.int,false⟩ (.call (site file "5:15") (refName "award")
     [.var (site file "5:21" .lvalue) "d1"])],
   .ret (some (.binary (site file "6:10") "+" (read "6:10" "d1") (read "6:18" "d2")))]

def Entry (p : Program) (file : String) (n : Int) : Prop :=
  initial p = .live [.exec (.block (statements file n)), .endCall "main" .int] [] {}

theorem input_literal {n : Int} {file pos : String} (fits : Fits n) :
    literal (site file pos) n = .num n := by
  change convert .int n = _
  have h := arithmetic_int fits
  simp [arithmetic] at h
  split at h <;> simp_all

end Theseus.Library.Tutorial
