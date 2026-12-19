import Theseus.Applications.ReverseCompat
import Theseus.Applications.ReverseResults
import Theseus.Library.Reverse.Results

open Theseus Library.Reverse

example : type_of% (@implementation) := @Applications.Range.implementation
example : type_of% (@spec) := @Applications.Range.spec
example : type_of% (@verified) := @Applications.Range.verified
example : type_of% (@safe) := @Applications.Range.safe
example : type_of% (@only) := @Applications.Range.only
example : type_of% (@exact_result) := @Applications.Range.exact_result
example : type_of% (@wrong_result) := @Applications.Range.wrong_result
