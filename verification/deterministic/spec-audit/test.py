#!/usr/bin/env python3
"""Mutation controls over the reader's byte streams. Never change archived evidence."""
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
from unittest.mock import patch

spec = spec_from_file_location("panel", Path(__file__).with_name("check.py"))
panel = module_from_spec(spec)
spec.loader.exec_module(panel)


def main():
    args = panel.arguments()
    root, inspect = args.root.absolute(), args.inspection.absolute()
    read = panel.read
    summary = panel.check(**vars(args))
    panel.require(summary["checked"] == 12 and sum(summary["replay"].values()) == 36, "positive panel")
    cases = []

    def reject(name, expected, replacements):
        def altered(path):
            return replacements[path] if path in replacements else read(path)
        with patch.object(panel, "read", altered):
            try:
                panel.check(**vars(args))
            except ValueError as failure:
                if expected not in str(failure):
                    raise
                cases.append(name)
                return
            raise ValueError(f"accepted {name}")

    def mutate(name, path, before, after, error):
        data = read(path)
        panel.require(before in data, f"invalid fixture {name}")
        reject(name, error, {path: data.replace(before, after, 1)})

    # Change the aggregate and the corresponding module together to defeat
    # a mere equality check between two copies of the same false assertion.
    status = root / "status.jsonl"
    rows = read(status).splitlines(keepends=True)
    for name, module, i, fields in [
        ("unknown-as-proof", "original/DebitQuestions", 3, dict(checked=True, theorem="Debit.positive")),
        ("survival-as-defect", "equivalent/DebitSurvival", 13, dict(status="contractCounterexample")),
        ("leak-as-execution", "ownership/UniqueContract", 14, dict(status="executionWitness")),
        ("permission-as-witness", "original/DebitQuestions", 2, dict(query="Test.witness 5 2")),
        ("wrong-observation", "original/DebitGood", 8, dict(query="Test.witness 5 2")),
        ("sibling-direction", "original/DebitGood", 9, dict(query="Test.unreachable false overdrawn 5 1")),
        ("changed-site", "body/DebitBodyEdit", 11, dict(site="tests/framework/specification/debit.cpp:2:7")),
        ("wrong-contract", "contract/DebitContractEdit", 10, dict(contract="exactly")),
        ("numeric-flag", "original/DebitQuestions", 0, dict(checked=1)),
        ("renamed-proof", "ownership/UniqueWitness", 16, dict(theorem="TransferCheck.released")),
    ]:
        path = root / (module + ".log")
        panel.require(rows[i] in read(path), name)
        changed = json.dumps(dict(json.loads(rows[i]), **fields), sort_keys=True,
                             separators=(",", ":")).encode() + b"\n"
        reject(name, "typed trace", {p: read(p).replace(rows[i], changed) for p in [path, status]})
    reject("missing-status", "ordered status", {status: b"".join(rows[:-1])})
    reject("bad-order", "ordered status", {status: b"".join(reversed(rows))})
    mutate("duplicate-field", root / "original/DebitQuestions.log", b"{", b'{"checked":true,', "typed trace")
    src = panel.ROOT / panel.SUITE
    mutate("witness-import", src / "DebitBody.lean", b"import DebitSource", b"import DebitOne", "source")
    mutate("changed-intent", src / "DebitContract.lean", b"observe n y", b"observe n z", "source")
    reject("swapped-code", "translation", {root / "contract/DebitProgram.lean": read(root / "body/DebitProgram.lean")})
    reject("wrong-object", "object inventory", {root / "contract/DebitProgram.olean": read(root / "body/DebitProgram.olean")})
    mutate("audit-root", inspect / "body/Payload.lean", b"Debit.changedCode", b"Debit.changedPost", "wrong role")
    mutate("wrong-role", inspect / "equivalent/Payload.lean", b"import DebitOne", b"import DebitBody", "wrong role")
    mutate("coverage-warning", inspect / "original/coverage.log", b"proof", b"warning", "coverage")
    mutate("missing-replay", inspect / "ownership/actual", b"replaying Payload\n", b"", "acknowledgements")
    mutate("extra-replay", inspect / "body/actual", b"Payload", b"Payload\nreplaying DebitOne", "acknowledgements")
    if args.archive:
        command, _, _, _ = args.archive
        mutate("failed-command", command, b'"status": 0', b'"status": 1', "unsuccessful")
        mutate("role-leak", command, b'"LEAN_PATH": "', b'"LEAN_PATH": "/other:', "role visibility")
    print(json.dumps({"rejected": len(cases), "controls": cases}))


if __name__ == "__main__":
    main()
