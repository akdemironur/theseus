import OwnerComplete

/-! The recovery caller must destroy its inner owner first. Keep the
    exact expected history independent of the solver and its output. -/
namespace PublicUses
open Theseus Owner Owner.Client Owner.Install Owner.Provider

def expected : Logic.Word :=
  [.entered ⟨⟨14,0⟩,0,names.destroy⟩] ++ disposed names src occupied

end PublicUses
