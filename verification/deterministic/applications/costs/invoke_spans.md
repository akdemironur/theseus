# The five public invocation jobs

The [assignment](invoke_spans.json) covers 28 Lean files in
[invoke](../../../../tests/framework/invoke/README.md), both common audit
modules, eight invocation framework files and selected public inputs and
comparisons. It includes every Lean file named in the five rows' evidence
and support in [applications.json](../applications.json). The 29 distinct
evidence files alone contain 1,281 lines and 14,314 tokens.

The eight commands occupy **18 lines and 247 tokens**. Their complete
files occupy 117 lines and 784 tokens. Six further handwritten support
files add **7,731 tokens**, of which 5,974 are for the mixed client.
Those costs remain visible even when only the invocation is displayed.

## Scope and counts

[spans.py](spans.py) reads one-based inclusive ranges, pins each source
and charges each path and line once per union. Physical lines include
layout and comments. The [original meter](../../../../scripts/framework_measure.py)
strips comments before counting lexical tokens, including string payloads.
M counts proof, adapter and hint. Meter U adds specification, model,
representation, invariant and domain. **Handwritten** also includes setup
and audit. Generated translations have a separate primary category.

| Scope tag | Files | Lines | Tokens | M | Meter U | Handwritten |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| direct | 8 | 117 | 784 | 202 | 486 | 784 |
| support | 6 | 629 | 7,731 | 6,233 | 7,270 | 7,731 |
| gate | 8 | 239 | 2,852 | 0 | 0 | 2,852 |
| runner | 1 | 228 | 3,016 | 0 | 0 | 3,016 |
| comparison | 26 | 1,433 | 15,511 | 8,567 | 12,108 | 15,511 |
| imported | 27 | 3,015 | 39,385 | 23,557 | 37,200 | 39,385 |
| engine | 8 | 769 | 8,226 | 5,471 | 6,644 | 8,226 |
| native | 6 | 3,141 | 30,858 | 0 | 0 | 0 |
| Union | 90 | 9,571 | 108,363 | 44,030 | 63,708 | 77,505 |

The revised launcher checks the job identity, roles, installation and
endpoint reports. It adds 1,469 setup tokens to the earlier assignment.
The standalone [reader tests](../../../../tests/framework/invoke/ProfileControls.lean)
add 90 lines and 1,317 tokens outside the 90 files. No worker imports them.

The Queue engine adapter at lines 75–113 of
[InvokeStore](../../../../Theseus/Framework/InvokeStore.lean) lost one
token when `exposeFacts` dropped `partial`. The interval boundaries,
eight command sites and all five jobs' direct and support files are
unchanged. The [whole-file inventory](README.md) also tracks the
separate Python catalog change.

In this assignment `direct` covers the [proof workers](../../../../tests/framework/invoke/jobs.json),
`support` their job-local helpers and `gate` the five audit files plus
Check, KernelDeps and AuditModules. Their union gives the source copied
for the invocation arm by the `runner`, One.lean. Each task pays for the
three common checks. Their 1,093 tokens enter the union once.

| Job | Commands | Direct files, tokens | Support | Gate | Job M | Job meter U | Job handwritten |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| award | 20 | 60 | 0 | 1,343 | 20 | 20 | 1,403 |
| erase | 29 | 93 | 0 | 1,332 | 29 | 76 | 1,425 |
| queue | 64 | 151 | 1,182 | 1,438 | 596 | 1,183 | 2,771 |
| unique | 65 | 161 | 575 | 1,434 | 571 | 585 | 2,170 |
| combined | 69 | 319 | 5,974 | 1,677 | 5,219 | 5,892 | 7,970 |
| Union | 247 | 784 | 7,731 | 2,852 | 6,435 | 7,756 | 11,367 |

Other scopes expose some costs outside those jobs.

* `imported` includes the award contract, circular model and mutation
  laws, queue public adapter, pointer representation and ledger, all ten
  tagged owner operation implementations and mixed client contracts,
  bindings and local rules. The award contract alone adds 50 meter U.
* `engine` covers Invoke*.lean, including erase's suffix invariant,
  rank and list laws in InvokePlan. `native` covers the six checked-in
  header and program translations for award, queue and unique.
* `comparison` includes seven invocation controls and public repeats,
  thirteen additional evidence files (`mapped`) and six supporting
  reference files (`reference`). This keeps separate the public proof
  comparisons, prior linked results and controls. For example Queue B,
  Unique A and the BA consumer differ from the selected jobs. The queue
  and unique reference files also supply some installed sibling proofs
  (`provider`). They stay charged once. This scope is not a matched baseline.

## Generated receivers from the earlier development run

These observations predate the engine edit. No receivers were regenerated
for the static recount. The [surface audit](../../invoke-audit/README.md) records each worker's
`declarationSource`. For these development outputs, the copied invocation
sources, support and gates matched this checkout. Each declaration matched
the text in the audited inclusive `claims.*.lines` of its corresponding
`explicit` worker. The eight rendered files also contain copied handwritten
preambles and trailers, a new open line and separators.

| Job | Declarations | Declaration lines | Declaration tokens | Whole rendered lines | Whole rendered tokens |
| --- | ---: | ---: | ---: | ---: | ---: |
| award | 9 | 22 | 267 | 42 | 315 |
| erase | 9 | 22 | 290 | 44 | 362 |
| queue | 10 | 26 | 317 | 60 | 420 |
| unique | 10 | 26 | 317 | 61 | 429 |
| combined | 9 | 22 | 260 | 65 | 526 |
| Total | 47 | 118 | 1,451 | 272 | 2,052 |

The declarations contribute 158 body, 135 caller, 78 selected, 248
lookup, 129 linked, 126 installed, 156 verified, 82 safe, 132 witness
and 207 outcome tokens. Combined has no library body. Installations
supply four, eight and nine arguments for queue, unique and combined.
The explicit arm re-elaborates generated declarations with the same
support. It supplies no independent handwritten control or savings figure.

To reproduce these source counts, use the meter on each whole rendered
worker and sum the corresponding disjoint claim lines. Compare those
lines with the exported declarations before counting. The SHA256 of
sorted UTF-8 lines `<file SHA256>  <task>/<worker>.lean` with two spaces
and LF endings for the eight explicit files is
`c8f62b013ce789f34a2b2e91a87aadf2f131ce1ab370dc0825f9b9f240b6dfa4`.
The development surface report SHA256 is
`94031332a6db2b5f994672117f380f2d08d40f9d2fbe12e4a942681eac9eccec`.

## Review conventions and tags

* Each row holds first line, last line, primary category, task IDs and
  tags. One scope applies per row. `body`, `client`, `link`, `witness`
  and `control` may overlap on a command. `adequacy` and `outcome`
  refine some link rows. Deduplicate before summing.
* `setup` includes imports, context, resource limits and runner code.
  `audit` includes endpoint, dependency and diagnostic checks. Public
  statements use `specification`, abstract transitions `model`, ownership
  and layout `representation`, maintained facts and ranks `invariant`,
  separate mathematical and view laws `domain`. Spatial updates and
  program derivations use `proof`. `adapter` includes interface packaging,
  selection and tactic generation. `hint` includes registrations and
  provider lists. Internal signatures follow their implementations.
  A mixed invocation line is proof, a separate contract line specification.
* `lean` marks language. `historic` means identical bytes at the same path
  in [launch](../../baseline-policy.json) revision `2340ec3`, including the six
  translations. The other 52 files are `development`. `launch` marks
  files named in that evidence role. `helper`, `law`, `registration`,
  `generator`, `command`, `dependency`, `infrastructure` and `collateral`
  flag supporting code, laws, registered inputs, generation, invocation
  sites, dependency checks, tooling and incidental material respectively.
* `physical` and `math` flag concrete and abstract work. `literal` flags
  selected hardcoded details including combined's block numbers 11 and 6,
  positions, identifiers and source coordinates. The combined imported
  client still contains handwritten syntax. These remain obstacles to
  counting this example as a fully migrated script.
* `specification-only`, `domain-assisted` and `contract-only` describe
  the declared invocation profiles after tuning. `interactive` flags
  manual replay work. The tags do not certify the entire available
  environment or imply first-attempt closure.

Outside these Lean counts, the five named C++ sources and eight headers
including AB's local include chain total 236 lines and 1,446 tokens.
The frozen expected profile and jobs manifest add 685 and 209 lexical
tokens respectively under the meter's plain-text pattern. The assignment
omits flat generated imports, much provider and transitive support,
external tooling, proof terms and object bytes. See the [wider inventory](README.md).
There is no shared discount, full cost, fresh validation or impact claim.
