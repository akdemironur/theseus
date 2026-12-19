import Theseus.Framework.Automatic.Observation
import ReadingHeader
import Thermometer

namespace checks
open Theseus Theseus.Framework Theseus.Framework.Automatic

def sample := cpp_select% (select readingheader_declarations (.free "sample"))

attribute [local cpp_ledger] Observation.alone

theorem sampled (spec : Observation thermometer sample.key 37) : Complete thermometer 37 := by
  cpp_client

theorem sampleLink : Header.Linked readingheader thermometer := by
  constructor <;> first | rfl | decide

theorem measured {p : Program} (link : Header.Linked readingheader p) :
    Observation p sample.key 37 := by
  apply Observation.constant (sample.link link) <;> rfl

theorem sampleVerified : Logic.VerifiedMain thermometer (· = 37) (fun _ => False) :=
  (sampled (measured sampleLink)).verified

end checks
