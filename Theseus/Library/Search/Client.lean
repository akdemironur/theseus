import Theseus.Library.Search.ClientRules

/-! Open caller proof. Either specialization can be used with the
same range arguments. Only the public first-match contract is needed. -/
namespace Theseus.Library.Search.Caller

theorem verify {p : Program} {f : File} {a : Input}
    (entry : Entry f a p) (ok : Conditions f a) (spec : Spec p a.d) :
    Logic.VerifiedMain p (· = a.answer) (fun _ => False) :=
  start entry ok (fun _ => use_search ok spec)

end Theseus.Library.Search.Caller
