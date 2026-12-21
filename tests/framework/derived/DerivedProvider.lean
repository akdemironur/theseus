import DerivedCombined
import CombinedDeclare

/-! The installer indexes providers by syntactic head. Export the old constructor
    theorem at the source-derived head, with no transport or added premise. -/
namespace DerivedPair
open Combined Combined.Native

theorem constructors : projected.requireOwners Pair.clientAB ab.b ab.ctor Install.viewB :=
  Install.declareAB

#print axioms constructors
end DerivedPair
