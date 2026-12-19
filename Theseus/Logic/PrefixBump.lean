import Theseus.Logic.RefParam
import Theseus.Logic.PreInc
import Theseus.Logic.Programs

namespace Theseus.Logic

def prefixDef (id file : String) : Func :=
  let l (s : String) := Info.mk .int .lvalue (file ++ s)
  let r (s : String) := Info.mk .int .prvalue (file ++ s)
  let inc := Expr.unary (l ":1:27") "++" false (.var (l ":1:29") id)
  ⟨"_Z4bumpRi", [⟨id,.int,true⟩], .int, .block [
    .ret (some (.cast (r ":1:27") "LValueToRValue" inc))], false⟩

theorem prefix_body {p : Program} {id file : String}
    (defn : p.funcs.find? (·.name == "_Z4bumpRi") = some (prefixDef id file))
    (method : id ≠ "this") : Bump p := by
  intro i k vs m a b n h range upper
  refine (ref_entry defn method rfl h i k vs).trans ?_
  let l (s : String) := Info.mk .int .lvalue (file ++ s)
  let r (s : String) := Info.mk .int .prvalue (file ++ s)
  let inc := Expr.unary (l ":1:27") "++" false (.var (l ":1:29") id)
  let read := Expr.cast (r ":1:27") "LValueToRValue" inc
  let dst := putInt m a b (n+1)
  let entry := (bindRef m id a).enter
  let tailK := Instr.leave :: .endCall "_Z4bumpRi" .int :: k
  refine To.step (u := .live (.exec (.ret (some read)) :: tailK) vs entry) rfl rfl ?_
  have hx := h.bindRef id
  have update : Eval p inc entry (.loc a) (bindRef dst id a).enter := by
    refine Eval.preinc (Eval.var (lookup_ref m id a)) rfl hx.modifiable hx.load ?_ (hx.write _)
    unfold Fits at *
    omega
  have ret : Eval p read entry (.num (n+1)) (bindRef dst id a).enter :=
    Eval.load update ((h.put _).bindRef id)
  refine (To.ret ret).trans ?_
  change To p (.live (.leave :: .jump .ret :: .endCall "_Z4bumpRi" .int :: k)
    (.num (n+1) :: vs) (bindRef dst id a).enter) _
  refine (To.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: k) (.num (n+1) :: vs) (bindRef dst id a)) rfl rfl ?_
  exact To.leave (m := bindRef dst id a) rfl

theorem prefix_bump : Bump bumpManyPrefix :=
  prefix_body (file := "tests/fixtures/logic/bump_many_prefix.cpp") (id := "d0") rfl (by decide)

end Theseus.Logic
