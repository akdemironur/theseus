import EmptyFirst
import EmptyReview

run_meta do
  EmptyAudit.numbered (← Lean.getEnv) `EmptyFirst [1,2,3,4,5,6,7]
