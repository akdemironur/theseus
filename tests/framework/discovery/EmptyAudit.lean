import EmptyRefute
import EmptyControls
import EmptyReview

namespace EmptyAudit
open Lean Theseus Tests Framework.Buffer

private def sources : List (Name × Name) := [
  (``EmptyExtensions.countEqual, `IndependentCount),
  (``EmptyExtensions.lowerBound, `IndependentCut),
  (``EmptyExtensions.backward, `Examples.Back),
  (``EmptyExtensions.gap, `Examples.Gap),
  (``EmptyExtensions.classify, `Examples.Classify),
  (``EmptyExtensions.reload, `Examples.Reload),
  (``EmptyExtensions.overshoot, `Examples.Overshoot),
  (``EmptyExtensions.weight, `Examples.Weight),
  (``EmptyExtensions.expand, `Strength.Affine),
  (``EmptyExtensions.shift, `Strength.Content),
  (``EmptyExtensions.mirror, `Strength.TwoEnds),
  (``EmptyExtensions.descend, `Signed.Down),
  (``EmptyExtensions.band, `Signed.Band),
  (``EmptyExtensions.rotateLeft, `Demo.Transfer.Positive5),
  (``EmptyExtensions.uniform, `Demo.Transfer.Positive7)]

run_meta do
  let env ← getEnv
  let roots := sources.map Prod.fst
  unless roots.length == 15 && roots.Nodup && (sources.map Prod.snd).Nodup do
    throwError "missing independent provider"
  for (n,ns) in sources do checkedExtension env n ns
  let blocked := [`Demo.Auto,`Demo.CountEqual,`Demo.LowerBound,``Scalar.implement,``Scalar.Contract.call]
  checkModules env [`Theseus.Framework.EmptyCall,`EmptyExtensions,`EmptyChecks,`EmptyRefute,
    `EmptyInput,`EmptyControls] blocked [``Mutable.Nullable.call,``Scalar.Run.stopped,
      ``Mutable.emptyOfBody,``Mutable.EmptyBody.finish,``Mutable.existsReturned,
      ``Scalar.Body.finish,``Mutable.invoke,``Mutable.implement]
  for (root,ns) in [(``EmptyChecks.count,`IndependentCount),(``EmptyChecks.lower,`IndependentCut)] do
    checkPass env [root] (`EmptyControls :: blocked)
      [ns ++ `correct,``Mutable.Nullable.call,``Mutable.emptyOfBody,``Scalar.Run.stopped]
  let wrong ← try
    checkedExtension env ``EmptyExtensions.countEqual `IndependentCut
    pure true
  catch _ => pure false
  if wrong then throwError "accepted swapped provider"
  let helper := [``EmptyControls.concealed]
  checkPass env helper [] [``IndependentCount.correct]
  let hidden ← try
    separate env `IndependentCount helper
    pure true
  catch e =>
    unless (← e.toMessageData.toString).endsWith "depends on forbidden IndependentCount.correct" do
      throw e
    pure false
  if hidden then throwError "accepted hidden allocated proof"
  logInfo "15 separate empty paths, six modules and two query roots checked"

end EmptyAudit
