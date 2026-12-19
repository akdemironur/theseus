import Theseus.Applications.ReusingResult
import Theseus.Library.Mini.Results

/-! Only the comparison sees both caller proofs. -/
open Theseus Library.Mini Applications.Reusing
example : type_of% (@Caller.complete) := @complete
example : type_of% (@Caller.verify) := @verify
example : type_of% (@clientVerified) := @compare
example : type_of% (@clientVerified) := @verified
example : type_of% (@Theseus.Library.Mini.exactResult) := @Applications.Reusing.exactResult
example : type_of% (@reject_early) := @rejectEarly

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def req := cpp_select% (inspect program)

example : ¬ accepts {req with args.copies := 2} = true := by decide +kernel
example : ¬ accepts {req with args.noOps := [req.args.capacity+1]} = true := by decide +kernel
example : ¬ Caller.Entry program req.file {req.args with request := 6} := by
  intro h
  cases h
