# From a C++ requirement to a reviewed theorem

Review the input domain, return value and side effects on the application’s
own translation unit. Check the model assumptions before replaying the proof.

## Check the generated contract

| Procedure | Regression check |
| --- | --- |
| Pin a build entry per target. Register independent targets concurrently with explicit names. | [Two macro values, a second file and two separate replays](../tests/terminal/target_entries.py) |
| [Preview and start](QueryContracts.md) select, translate and prepare the files in one invocation. | [Byte-for-byte previews, conflicting names and simultaneous registrations](../tests/terminal/start.py) |
| Generate both author files for eight query contracts. Review parameter roles explicitly. | [All eight operations, reordered parameters and a deliberately wrong objective](../tests/terminal/query.py) |
| Ask for an input on which the contracts disagree, including domain membership. Turn the answers into checked Lean statements. | [Question lower bound and separating pair](../tests/terminal/Interview.lean), [decision tree and changed-spec control](../tests/terminal/spec.py) |

## Operating loop for an agent

1. Extract requirements and expected results independently of implementation
   outputs. Run `theseus spec --examples cases.json --json` for a query.
   If a question remains, answer from the requirement. Leave genuinely
   unknown intent open.
2. Use `theseus start --target NAME --function SIGNATURE --tu FILE --preview --json`
   with the chosen `--contract` or `--examples` when applicable. Inspect
   the build flags, parameter order, domain, objective and memory frame.
   For unsupported shapes, omit the named contract and author a manual one.
3. Drop `--preview` to create a fresh target. Review the actual generated
   files. Record the reviewed lock independently of the proof workspace.
   Use explicit targets for every command in a shared project.
4. Use `check --json`, `goals` and [session trials](TerminalAPI.md) for
   feedback. When a step fails, distinguish a translation failure, an open
   proof and an observed mismatch. Keep the agreed spec fixed.
5. For a semantic statement, require `trust --expect-lock DIGEST --json`
   and the [semantic boundary and empty-kernel replay](Trust.md).
   Record coverage gaps and external translation assumptions with the
   theorem. A library-profile proof has a different boundary.

## Import a Mapnik specialization

The [Mapnik Source Over method](https://github.com/mapnik/mapnik/blob/83956155128ab61b7292eedd0a623e21dd6d5b2f/deps/agg/include/agg_pixfmt_rgba.h#L842-L858)
uses a class-local `value_type` alias. [Selection](Selection.md) resolves the
alias for each concrete class. The [regression](../tests/terminal/Selection.lean)
checks two element types in one caller and rejects shadowing and unsupported types.
