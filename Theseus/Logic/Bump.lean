import Theseus.Logic.RefParam
import Theseus.Logic.PreInc
import Theseus.Logic.Programs

namespace Theseus.Logic

/-- The only differences between the three imported definitions are
incidental locations. The parameter ID is also left abstract. -/
def bumpDef (id file : String) : Func :=
  let l (s : String) := Info.mk .int .lvalue (file ++ s)
  let r (s : String) := Info.mk .int .prvalue (file ++ s)
  let read (s : String) := Expr.cast (r s) "LValueToRValue" (.var (l s) id)
  ⟨"_Z4bumpRi", [⟨id,.int,true⟩], .int, .block [
    .eval (.binary (l ":1:20") "=" (.var (l ":1:20") id)
      (.binary (r ":1:24") "+" (read ":1:24") (.lit (r ":1:28") 1))),
    .ret (some (read ":1:38"))], false⟩

theorem bump_entry {p : Program} {id file : String}
    (defn : p.funcs.find? (·.name == "_Z4bumpRi") = some (bumpDef id file)) (method : id ≠ "this")
    {m : Memory} {a : Addr} {b : Block} {n : Int} (h : HasInt m a b n)
    (i : Info) (k : Code) (vs : Stack) :
    To p (.live (.invoke i "_Z4bumpRi" [0] :: k) (.loc a :: vs) m)
      (.live (.exec (bumpDef id file).body :: .endCall "_Z4bumpRi" .int :: k) vs (bindRef m id a)) :=
  ref_entry defn method rfl h i k vs

theorem bump_body {p : Program} {id file : String}
    (defn : p.funcs.find? (·.name == "_Z4bumpRi") = some (bumpDef id file)) (method : id ≠ "this") :
    Bump p := by
  intro i k vs m a b n h range upper
  refine (bump_entry defn method h i k vs).trans ?_
  let l (s : String) := Info.mk .int .lvalue (file ++ s)
  let r (s : String) := Info.mk .int .prvalue (file ++ s)
  let read (s : String) := Expr.cast (r s) "LValueToRValue" (.var (l s) id)
  let plus := Expr.binary (r ":1:24") "+" (read ":1:24") (.lit (r ":1:28") 1)
  let store := Expr.binary (l ":1:20") "=" (.var (l ":1:20") id) plus
  let dst := putInt m a b (n+1)
  let tailK := Instr.leave :: .endCall "_Z4bumpRi" .int :: k
  let bodyK := Instr.exec (.ret (some (read ":1:38"))) :: tailK
  let entry := (bindRef m id a).enter
  refine To.step (u := .live (.exec (.eval store) :: bodyK) vs entry) rfl rfl ?_
  have sum : Eval p plus entry (.num (n+1)) entry := by
    refine Eval.add (n := n) (y := 1) rfl (fun _ _ => rfl) ?_ ?_ ?_
    · exact Eval.load (Eval.var (lookup_ref m id a)) (h.bindRef id)
    · have hl : literal (r ":1:28") 1 = .num 1 := by
        change convert .int 1 = _
        have z := arithmetic_int (n := 1) (by constructor <;> decide)
        simp [arithmetic] at z
        split at z <;> simp_all
      rw [← hl]; exact Eval.lit
    · unfold Fits at *; omega
  have save : Exec p (.eval store) entry (bindRef dst id a).enter :=
    Exec.discard (Eval.assign sum (Eval.var (lookup_ref m id a)) (h.bindRef id))
  refine (save _ _).trans ?_
  have ret : Eval p (read ":1:38") (bindRef dst id a).enter (.num (n+1)) (bindRef dst id a).enter :=
    Eval.load (Eval.var (lookup_ref dst id a)) ((h.put _).bindRef id)
  refine (To.ret ret).trans ?_
  change To p (.live (.leave :: .jump .ret :: .endCall "_Z4bumpRi" .int :: k)
    (.num (n+1) :: vs) (bindRef dst id a).enter) _
  refine (To.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: k) (.num (n+1) :: vs) (bindRef dst id a)) rfl rfl ?_
  exact To.leave (m := bindRef dst id a) rfl

theorem reference_bump : Bump reference :=
  bump_body (file := "examples/reference.cpp") (id := "d0") rfl (by decide)

theorem many_bump : Bump bumpMany :=
  bump_body (file := "tests/fixtures/logic/bump_many.cpp") (id := "d0") rfl (by decide)

theorem restore_bump : Bump restore :=
  bump_body (file := "tests/fixtures/logic/restore.cpp") (id := "d0") rfl (by decide)

end Theseus.Logic
