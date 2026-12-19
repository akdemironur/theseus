import Theseus.Applications.SeekResults
import Theseus.Library.Search.Results

open Theseus Library.Search

example : type_of% (@Caller.verify) := @Applications.SeekClient.verify
example : type_of% (@Caller.cleanup) := @Applications.SeekClient.cleanup
example : type_of% (@Caller.reclaimed) := @Applications.SeekClient.reclaimed
example : type_of% (@verifiedPointer) := @Applications.SeekClient.verifiedPointer
example : type_of% (@verifiedCursor) := @Applications.SeekClient.verifiedCursor
example : type_of% (@safePointer) := @Applications.SeekClient.safePointer
example : type_of% (@safeCursor) := @Applications.SeekClient.safeCursor
example : type_of% (@witnessPointer) := @Applications.SeekClient.witnessPointer
example : type_of% (@witnessCursor) := @Applications.SeekClient.witnessCursor
example : type_of% (@exactPointer) := @Applications.SeekClient.exactPointer
example : type_of% (@exactCursor) := @Applications.SeekClient.exactCursor
example : type_of% (@reject_late) := @Applications.SeekClient.reject_late
example : type_of% (@reject_outside) := @Applications.SeekClient.reject_outside
