import Theseus.Framework.Automatic.ScalarMode

/-! One provider for two independent operation tables, with a single
lexical order, separation check and destruction budget. -/
noncomputable section
namespace Theseus.Framework.Automatic

structure Together {α β : Type} (p : Program) (T : Table α) (U : Table β) : Prop where
  left : T.Destructor p
  right : U.Destructor p

namespace Together
variable {α β : Type} {p : Program} {T : Table α} {U : Table β}

theorem destroy (both : Together p T U) : (T.sum U).Destructor p :=
  Table.Destructor.sum both.left both.right

@[cpp_ledger] def provider (both : Together p T U) : Provider p (α ⊕ β) :=
  ⟨(T.sum U).bookWith (T.sum U).ordered, (T.sum U).charge, Table.Destructor.cleanup both.destroy⟩

/-- When the caller also declares integer locals, give it this single
contract in place of the pair. Older scalars retire at the final expire. -/
theorem withInt (both : Together p T U) : WithInt p (T.sum U) :=
  ⟨both.destroy⟩

end Together
end Theseus.Framework.Automatic
