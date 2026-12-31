---
name: theseus-verify
description: Select a C++ function from a Clang CMake build, prepare a reviewable Lean requirement, or prove an approved Theseus contract.
---

Use the installed `theseus` and the matching guides under `docs/`. Run `theseus doctor --json` and read `docs/Terminal.md`. Use a separate working directory for each experiment.

1. Identify the target, real build entry and overload. Preview the generated import. Report ambiguities or unsupported syntax. Preserve the project's build flags.
2. If asked to prepare a proposal, put its admissible inputs, realizable calls, returned value, alias rules, frame and lifetime behavior in ordinary Lean. Show the full expanded spec and relevant C++ to the reviewer. A local regression digest carries no approval.
3. As a proof worker, require the externally approved digest. Run `theseus review --target NAME --expect-lock DIGEST --json`. Stop on drift. Never issue lock commands, edit approved inputs, replace the agreement or promote a digest taken from the working directory.
4. Work only on assigned proof sources. Follow `docs/TerminalProof.md` and `docs/Tasks.md`. Use `check --changed` and compact session requests. Preserve goal IDs and source locations. Discard stale branches. Report unfinished proofs and timeouts as unresolved.
5. Recheck with `theseus trust --target NAME --expect-lock DIGEST --json`. Require the exact digest, a semantic statement, no open goals or obligations and empty-kernel replay. Report the result, assumptions and remaining limits. An archived bundle cannot establish the state of today's C++.
6. For a refutation use a separate regression project and a checked execution on an admissible input. Never present an excluded input or failed proof attempt as a counterexample.
