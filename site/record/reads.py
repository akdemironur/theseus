"""Run from the unpacked three-searches directory to reproduce the illustration."""
from bisect import bisect_left
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

values = [2, 4, 5, 7, 7, 7, 9, 12]
keys = [2, 5, 7, 8, 13]
cases = ("rank", "binary", "stride")

# Replace the pointer in temporary copies so each subscript logs its index.
# These are sample C++ executions, separate from the three verification runs.
driver = """
#include <cstdio>
struct View {
    const int* elements;
    int operator[](int i) const {
        std::printf("%d ", i);
        return elements[i];
    }
};
"""
for case in cases:
    source = (Path(case) / "search.cpp").read_text()
    assert source.startswith("int lower_bound(const int* data,")
    driver += "namespace " + case + " {\n"
    driver += source.replace("const int* data", "View data", 1) + "\n}\n"

driver += "int main() {\nint xs[] = {" + ", ".join(map(str, values)) + "};\n"
for key in keys:
    for case in cases:
        call = f"{case}::lower_bound(View{{xs}}, {len(values)}, {key})"
        driver += f'std::printf("%d\\n", {call});\n'
driver += "}\n"

with TemporaryDirectory() as tmp:
    exe = Path(tmp) / "reads"
    subprocess.run(["c++", "-std=c++20", "-x", "c++", "-", "-o", exe],
                   input=driver, text=True, check=True)
    lines = iter(subprocess.check_output([exe], text=True).splitlines())

samples = {}
for key in keys:
    result = {"answer": bisect_left(values, key)}
    for case in cases:
        *reads, answer = map(int, next(lines).split())
        assert answer == result["answer"]
        result[case] = reads
    samples[key] = result
print(json.dumps({"values": values, "samples": samples}, indent=2))
