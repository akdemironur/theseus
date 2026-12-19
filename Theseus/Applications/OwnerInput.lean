import Theseus.Library.Unique.ClientSyntax

/-! Data appearing in the original public theorem types. The original
file descriptors reside with the earlier caller proofs. Keep those
proofs out of both clients and compare the two types separately. -/
namespace Theseus.Applications.Owning
open Library.Unique.Caller

def firstFile := source "examples/library/unique_a.cpp"
def secondFile := source "examples/library/unique_b.cpp"

end Theseus.Applications.Owning
