import tests.framework.diagnostics.Site
import Theseus.Library.Search.Raw
import Theseus.Library.Search.Translation

/-! Increment the live pointer local in the signed, four-element instance.
    Pointer movement requires proof that the cursor has not reached end. -/
namespace Theseus.Tests.Diagnostics.Search
open Framework Library.Search

def root := cpp_select% (definition library "_ZN6search13pointer_indexIiLj4EEEjRAT0__T_RKNS_5RangeIS1_EE")
def site := DiagnosticSite.atExpr root [2,1,0,0]
def binding : DiagnosticSite.Bound root ``root [2,1,0,0] 21 site :=
  DiagnosticSite.bind root ``root [2,1,0,0] 21 rfl rfl

abbrev names := Selection.int4.symbols.locals .raw
theorem selectedStep : site = Source.step Selection.int4.template names .raw := rfl
theorem distinct : names.Fresh := (Selection.fresh .int4).locals .raw

def target (w : Window Selection.int4.template) (m : Memory) (i padding : Nat) : Prop :=
  Query library (Source.step Selection.int4.template names .raw)
    (Raw.localAt w names m i padding).enter (.loc (Raw.it m))
    (Raw.localAt w names m (i+1) padding).enter

section
#cpp_probe_vc site : ∀ (w : Window Selection.int4.template) (m : Memory) (i padding : Nat),
  Inputs w m → names.Fresh → i < w.last → target w m i padding
end

section
attribute [local cpp_vc_rule] Raw.increment
#cpp_probe_vc site : ∀ (w : Window Selection.int4.template) (m : Memory) (i padding : Nat),
  Inputs w m → names.Fresh → target w m i padding
end

section
attribute [local cpp_vc_rule] Raw.increment
#cpp_probe_vc site : ∀ (w : Window Selection.int4.template) (m : Memory) (i padding : Nat),
  Inputs w m → names.Fresh → i < w.last → target w m i padding

theorem repaired (w : Window Selection.int4.template) (m : Memory) (i padding : Nat)
    (inputs : Inputs w m) (fresh : names.Fresh) (inside : i < w.last) :
    target w m i padding := by cpp_apply_vc
end

/-- The dictionary exposes the specialization to unification. Transfer
    its query to the exact imported expression and discharge name freshness. -/
theorem repairedAtSite (w : Window Selection.int4.template) (m : Memory) (i padding : Nat)
    (inputs : Inputs w m) (inside : i < w.last) :
    Query library site (Raw.localAt w names m i padding).enter (.loc (Raw.it m))
      (Raw.localAt w names m (i+1) padding).enter := by
  rw [selectedStep]
  exact repaired w m i padding inputs distinct inside

#print axioms repaired
end Theseus.Tests.Diagnostics.Search
