"""Check UniqueInt execution, disposal order and deleted copies at translation."""
import os
from pathlib import Path
import subprocess
import tempfile

CLI = os.environ.get("THESEUS", ".lake/build/bin/theseus")
INPUT = Path("examples/library")
HEADER = INPUT / "unique_int.hpp"


def check(source, expected, history):
    command = [CLI, "--link", HEADER, source]
    result = subprocess.run(command, capture_output=True, text=True, check=True)
    assert result.stdout == f"ok {expected}\n", result
    result = subprocess.run([CLI, "--all", *command[1:]], capture_output=True, text=True, check=True)
    assert result.stdout == f"complete\nok {expected}\n", result
    result = subprocess.run([CLI, "--allocations", *command[1:]],
                            capture_output=True, text=True, check=True)
    assert result.stdout == f"ok {expected}\n", result
    events = result.stderr.splitlines()
    assert events.pop() == "allocation boundary 0", result
    # Physical ids vary with automatic temporaries. Number only the acquired
    # objects and compare the precise order in which their lives end.
    ids = []
    for event, (action, index) in zip(events, history, strict=True):
        prefix, observed, block, kind, extent = event.split()
        assert (prefix, observed, kind, extent) == ("allocation", action, "single", "1"), result
        if action == "acquire":
            assert int(block) > 0 and block not in ids, result
            ids.append(block)
        assert ids[index] == block, result


check(INPUT / "unique_a.cpp", 42, [("acquire", 0), ("release", 0)])
check(INPUT / "unique_b.cpp", 20, [
    ("acquire", 0), ("acquire", 1), ("release", 0),
    ("acquire", 2), ("release", 2), ("release", 1),
])

# Positive partners use the same import, lookup and overload environment.
with tempfile.TemporaryDirectory() as tmp:
    source = Path(tmp) / "client.cpp"
    dst = Path(tmp) / "Client.lean"
    command = [CLI, "import", source, dst, "--name", "Demo.client", "--write",
               "--include", INPUT, "--link", HEADER]
    for statement in ["UniqueInt b({});", "UniqueInt b; b = {};"]:
        for operand in ["static_cast<UniqueInt&&>(a)", "a"]:
            source.write_text('#include "unique_int.hpp"\nint main() { UniqueInt a; ' +
                              statement.format(operand) + ' return 0; }\n')
            result = subprocess.run(command, text=True, capture_output=True)
            if operand == "a":
                assert result.returncode == 1 and "Clang rejected input:" in result.stderr, result
                assert "deleted" in result.stderr and "UniqueInt" in result.stderr, result
                assert dst.read_bytes() == before
            else:
                result.check_returncode()
                before = dst.read_bytes()
