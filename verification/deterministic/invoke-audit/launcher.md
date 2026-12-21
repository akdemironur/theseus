# What the offline receipt checks

The [launcher](../../../tests/framework/invoke/One.lean) checks the five
public selections before issuing a result. In the earlier version a
different job's proof and audit could be listed under the requested ID.
The independent [audit](README.md) would catch the mismatch later.
Comparing declaration counts alone was insufficient. Award and Erase
each export nine declarations.

The launcher now checks both input manifests and the three common
audit helpers plus the job audit against pinned bytes. Every arm gets
the same retained sources except for the generated replacement of the
command. Installation, ordered exports and provider reports have to
agree with the profile. The existing typed audits compare endpoints
and inspect dependencies in each arm. Only then can a full inventory
of named replay acknowledgements in both arms yield `checked.json`.
These checks are outside the generator. They constrain the receipt
for these public jobs, leaving the proof tactics available elsewhere.

## Development results

Use the five [public commands and reader controls](../../../tests/framework/invoke/README.md)
and the [independent reader](README.md) with their installed prerequisites.

| Job | First worker | Installer | Matched names per arm | Replayed modules per arm | Elapsed s |
|---|---:|---:|---:|---:|---:|
| Award | 9 | 0 | 8 | 5 | 25.60 |
| Erase | 9 | 0 | 8 | 5 | 27.43 |
| Queue | 6 | 4 | 9 | 7 | 40.66 |
| Unique | 6 | 4 | 9 | 7 | 42.90 |
| Combined | 5 | 4 | 8 | 10 | 78.37 |

All five produced both arms. Each arm has 47 declarations including
five selected definitions, 42 matched names and 34 replayed modules.
The separate reader checked 16 worker environments and its opaque
control. Eight audit mutations were rejected. The first Combined
attempt omitted the installed pair roots. Lean stopped at the first
import of `OwnerLifetime` in `Region`. The row uses the corrected
module path. The times describe single local checks, including both
arms and replay. They cannot establish comparative speed.

## Rejection controls

The [reader tests](../../../tests/framework/invoke/ProfileControls.lean)
exercise 20 synthetic failures. A second check changed one input at a
time in an external fixture. A switched worker and audit, a dropped
installer, duplicate ID, reversed job order and altered expectation all
failed input identity, as did replacing each common audit helper or
the job audit with a print statement. No compilation output directory
was created for those nine. With unchanged profiles and a wrong answer
in the worker itself, Lean reached the equality of 42 and 41 at
`examples/library/points.cpp` line 6. No failure wrote a receipt.

To reproduce the switched job with the installed project modules,
keep `root` and `d` absolute and use the project toolchain on PATH.

```sh
set -eu
root=$PWD
d=$(mktemp -d)
name=tests/framework/invoke
mkdir -p "$d/$name"
sed 's/"Award"/"Erase"/g; s/"AuditAward"/"AuditErase"/g' "$name/jobs.json" > "$d/$name/jobs.json"
if (cd "$d" && lean -j1 --run "$root/$name/One.lean" award "$d/result") > "$d/trace" 2>&1
then exit 1
fi
grep -F "changed invocation input $name/jobs.json" "$d/trace"
test ! -e "$d/result"
```

An installed toolchain, the pinned audit source and a trusted
environment for imported modules remain prerequisites. The receipt
does not isolate arbitrary changes to the compiler or plugins.
