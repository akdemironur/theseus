import Theseus.Framework.ProofData

/-! Contract checks for the inert candidate channel. Only the reflexivity
    candidate is claimed to be a proof. The other terms exercise the wire
    grammar without asserting that their constants or applications typecheck. -/
namespace Theseus.Tests.ProofData
open Lean Meta
open Theseus.Framework.ProofData

private def roundTrip (e : Expr) : MetaM (String × Expr) := do
  let data ← ofExcept (encode e)
  let out ← ofExcept (decode data)
  unless out.equal e do throwError "lost structure in {data}"
  return (data, out)

run_meta do
  let nat := mkConst ``Nat
  let arg := mkBVar 0
  let proof := mkLambda `x .default nat (mkApp2 (mkConst ``Eq.refl [.succ .zero]) nat arg)
  let claim := mkForall `x .default nat (mkApp3 (mkConst ``Eq [.succ .zero]) nat arg arg)
  let (_, out) ← roundTrip proof
  Meta.check out
  unless ← isDefEq (← inferType out) claim do throwError "changed judgment"
  let wrong := mkForall `x .default nat (mkApp3 (mkConst ``Eq [.succ .zero]) nat arg (mkNatLit 1))
  if ← isDefEq (← inferType out) wrong then throwError "stale claim accepted"
  let one := mkRawNatLit 1
  let (canonical, _) ← roundTrip one
  unless canonical == "[\"theseus.expr.1\",[[\"nat\",\"1\"]]]" do throwError "wire drift"

run_meta do
  let spelling := Name.str (.num (.str .anonymous "a.b") 42) "λ.z"
  let u := Level.imax (.max .zero (.succ .zero)) (.succ (.succ .zero))
  let c := mkConst spelling [u, .max u u, .zero]
  let t := mkSort (.imax u u)
  let v := mkProj spelling 3 (.app c (mkRawNatLit (2^132)))
  let b := mkLambda .anonymous .strictImplicit t (.app (.bvar 0) (.bvar 1))
  let lhs := mkLet spelling t v b false
  let rhs := mkLet spelling t v b true
  let str := mkStrLit "\"\n\t😀\\"
  let both := mkApp3 str lhs rhs (mkForall spelling .instImplicit t (.bvar 0))
  let more := mkApp both (mkForall .anonymous .implicit t (.bvar 0))
  let _ ← roundTrip more
  let clean := mkApp2 c (mkApp t v) (mkApp t v)
  let marked := mkApp2 c (mkApp (mkMData {} t) v) (mkApp t v)
  unless (← ofExcept (encode clean)) == (← ofExcept (encode marked)) do
    throwError "metadata affected interning"
  let mut wide := clean
  for _ in [:32] do wide := mkApp wide wide
  let (wire, _) ← roundTrip wide
  if wire.utf8ByteSize > 2048 then throwError "lost DAG sharing"

run_meta do
  for e in #[mkBVar 0, mkFVar ⟨`x⟩, mkMVar ⟨`x⟩, mkSort (.mvar ⟨`u⟩),
      mkConst `f [.param `u], mkConst `f (List.replicate 65 .zero), mkRawNatLit (2^4096)] do
    if let .ok _ := encode e then throwError "out-of-domain term"
  let row (r : String) := "[\"theseus.expr.1\",[" ++ r ++ "]]"
  for bad in #["", "{}", row "", row "[\"mvar\",0]", row "[\"fvar\",0]",
      row "[\"unknown\"]", row "[\"app\",1,2]", row "[\"app\",0,0]",
      row "[\"nat\",\"01\"]", row "[\"nat\",\"1\"]," , row "[\"nat\",1]",
      row "[\"bvar\",0]", row "[\"bvar\",9999999]", row "[\"bvar\",1e30]",
      row "[\"anon\"],[\"sort\",0]", row "[\"zero\"]",
      row "[\"nat\",\"2\"],[\"nat\",\"2\"],[\"app\",0,1]",
      row "[\"nat\",\"2\"],[\"nat\",\"1\"],[\"app\",1,0]",
      row "[\"nat\",\"2\"],[\"nat\",\"1\"]",
      row "[\"anon\"],[\"nat\",\"2\"],[\"let\",0,1,1,1,2]",
      row "[\"anon\"],[\"nat\",\"2\"],[\"lam\",0,1,1,4]",
      row "[\"nat\",\"2\"]" ++ "\n", row "[\"text\",\"\\u0031\"]",
      "[\"theseus.expr.2\",[[\"nat\",\"1\"]]]"] do
    if let .ok _ := decode bad then throwError "malformed data accepted {bad}"

end Theseus.Tests.ProofData
