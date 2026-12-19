import Theseus.Applications.DirectResults
import Theseus.Applications.ClientResults
import Theseus.Applications.IncrementLink
import Theseus.Logic.ReferenceLink
import Theseus.Logic.Results

/- Compare judgments only after independently building the replacements. -/
open Theseus
example : type_of% (@Logic.reference_bump) := @Applications.reference_bump
example : type_of% (@Logic.bump_spec) := @Applications.bump_spec
example : type_of% (@Logic.ref_spec) := @Applications.reference_spec
example : type_of% (@Logic.reference_client) := @Applications.referenceClient
example : type_of% (@Logic.reference_verified) := @Applications.implementationVerified
example : type_of% (@Logic.reference_verified) := @Applications.referenceVerified
example : type_of% (@Logic.reference_exact) := @Applications.referenceExact
example : type_of% (@Logic.reference_client) := @Applications.referenceDirect
example : type_of% (@Logic.reference_verified) := @Applications.referenceDirectVerified
example : type_of% (@Logic.reference_exact) := @Applications.referenceDirectExact
