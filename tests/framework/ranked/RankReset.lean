import ReuseReset

/-! Discharge resolution in the original environment. The only exposed
    equality is indexed by the full original world and its real receipt.
    The local implication and both parent branches remain in the caller. -/
namespace OwnerReset.Replay

theorem oldRanking (a : Args) :
    plan.resolve (world a Pair.b) = (prior a).answer := rfl

#print axioms oldRanking
end OwnerReset.Replay
