# Terminal JSON reference

Add `--json` to a command for a single `theseus.project/v1` object. Check the process exit code and `status`. Keep a target name on every request when multiple projects or agents share a build. Use `theseus help` for flags.

| Command | What to inspect |
|---|---|
| `doctor` | `ready`, SDK location and tool versions |
| `start --target NAME --function SIGNATURE --preview` | Build, translation and candidate before writing files. Repeat without preview and with `--expect-build DIGEST` to pin the previewed build. |
| `init`, `inspect`, `generate` | Separate steps for a selected database entry, overload and generated import. Inspect choices when ambiguous. |
| `lock` | Reviewer operation. The digest binds the selection, build, translation, spec, tasks, elaborated objects and tool identity. |
| `review --expect-lock DIGEST` | `reviewed` and `statement-only`. Compare the expanded spec and boundary. |
| `check --changed`, `goals`, `explain ID`, `suggest ID`, `profile` | Local feedback and dependencies. Use `check --fresh` to bypass reused elaboration. |
| `task graph`, `task compose` | [Named proof tasks](Tasks.md) and missing prerequisites |
| `trust --expect-lock DIGEST` | Require exit 0, `verified`, matching digest, semantic statement, no open goals or obligations and `trust.replay = empty-kernel`. |

## Edit loop

`theseus session --target search` accepts one JSON object per line. Each reply is one object. For example, after adding the [search checkpoint](TerminalProof.md), send

```jsonl
{"op":"state","compact":true}
{"op":"inspect","file":"search.cpp","line":7,"position":"before","compact":true}
{"op":"close"}
```

Compact replies keep goal IDs, sibling relationships, source points and targets. Use `why` with a `goal` ID for more detail. A `try` request takes a goal and tactic. A successful trial returns a fork. Pass it as `from` to continue on that branch. `ask` takes a local proposition as `question`. A proved or refuted answer concerns only that context. Compare forks with `diff`, abandon discarded forks and check the saved proof after edits. A stale fork cannot be resumed.

Exit 2 means open or inconclusive. Exit 1 means a failed command. For `lean_error`, use the diagnostic position. On `budget_exhausted`, reduce the step or request a bounded retry. Both leave the proof unresolved. On `stale`, stop using the old state, examine the diff and restore accidental edits. Use `reload` after restoring inputs. Intentional source or claim changes require a new review. Only the reviewer may accept a proposed change with `lock --update-source` or `lock --revision`. Preserve the old digest and its history. A new approval must be recorded independently.
