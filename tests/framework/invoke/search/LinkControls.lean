import LinkUses

/-! Wrong provider sets must not be repaired by a nearby closed proof.
    These tests run after both positive installations. -/
namespace PublicUses.Controls
open Theseus Owner Owner.Client Owner.Install Owner.Provider

example : Complete Pair.clientTransferB 12 15 (disposed names src dst) := by
  fail_if_success cpp_client via PublicUses.transfer from [transferOps]
  fail_if_success cpp_client via PublicUses.transfer from [recoverOps, singleStart]
  fail_if_success cpp_client via PublicUses.transfer from [transferOps, singleStart, singleStart]
  fail_if_success cpp_client via PublicUses.transfer from [transferOps, singleStart, legal]
  fail_if_success cpp_client via PublicUses.transfer from [transferred]
  fail_if_success cpp_client via PublicUses.recover from [transferOps, singleStart]
  cpp_client via PublicUses.transfer from [singleStart, transferOps]

example : Complete Pair.clientRecoverB 18 26
    expected := by
  fail_if_success cpp_client via PublicUses.recover from [recoverOps, bothStart]
  fail_if_success cpp_client via PublicUses.recover from [recoverOps, singleStart, legal]
  cpp_client via PublicUses.recover from [legal, bothStart, recoverOps]

end PublicUses.Controls
