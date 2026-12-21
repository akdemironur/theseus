# Exchanging checked plan choices

The [count](../../../tests/framework/receipts/ReceiptCount.lean) and
[reset](../../../tests/framework/receipts/ReceiptReset.lean) consumers
use `cpp_receipt%` to load literal data next to the importing source.
Build the inputs in [local replay](reuse.md) first. Keep `ref`, `proofs`,
`edits` and `parent` as absolute paths from those instructions. From the
repository root, use a new output path for this focused development check.

```sh
set -eu
export LEAN_NUM_THREADS=1
out="$parent/receipts"
mkdir "$out"
mkdir -p "$out/tests/framework"
export LEAN_PATH="$out:$parent/reuse/objects:$proofs/objects:$edits/oleans:$ref/oleans"
for m in Receipt ReceiptFile; do
  mod="Theseus/Framework/$m"
  lake env lean -j1 -o ".lake/build/lib/lean/$mod.olean" "$mod.lean"
done
for m in KernelDeps AuditModules AuditParts; do
  mod="tests/framework/$m"
  lake env lean -j1 -R . -o "$out/$mod.olean" "$mod.lean"
done
src=tests/framework/receipts
for m in ReceiptProfiles ReceiptExport ReceiptCount ReceiptReset ReceiptControls ReceiptAudit; do
  lake env lean -j1 -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
printf 'import ReceiptExport\n#eval main\n' > "$out/Export.lean"
lake env lean -j1 "$out/Export.lean" > "$out/export.jsonl"
cat "$src/count.json" "$src/reset.json" | cmp - "$out/export.jsonl"
lake env leanchecker -v Theseus.Framework.Receipt Theseus.Framework.ReceiptFile \
  ReceiptProfiles ReceiptCount ReceiptReset ReceiptExport ReceiptControls ReceiptAudit
```

The two files contain version 1, an annotated input profile and rule
ordinals in preorder. Each file is limited to 65,536 UTF-8 bytes and 64
ordinals below 256. The parser requires exact canonical JSON including
one final newline. The producer selects `[1,2]` for count and `[1]` for
reset. The profiles enumerate the source paths, symbolic binders,
applications, obligations and dependency names expected by these
consumers. These names classify a suggestion. They cannot establish
source freshness or a match between proofs.

[Receipt](../../../Theseus/Framework/Receipt.lean) consumes the indices
from the actual ordered policy. `Plan.Loaded.unique` rules out both a
different answer and unused instructions. `Plan.Checked.exchange` also
requires a validated original node, current arguments and final
substitutions, equality of all recorded typed reads, the expected profile
and the present premises. It yields the selection equation, completeness
and the local judgment. The validation predicates use neither ranking nor
encoding. The [dependency audit](../../../tests/framework/receipts/ReceiptAudit.lean)
checks these exclusions and disallows the original parents and the replaced
branch rules in the new proofs. Both edited parents still elaborate their
local implication with both program versions in scope.

* The signed raw-pointer count proof covers one iteration. It retains
  the miss, comparison and cursor progression, and proves the edited hit
  by assignment and addition. The independent observer is in the same module.
* Reset retains the empty arm with its destructor word and seven charged
  slots. The replacement arm captures the retired pointer and costs three
  slots, up from two. The module includes its own checked observer.
* [Controls](../../../tests/framework/receipts/ReceiptControls.lean)
  reject foreign, missing, unknown, reordered and trailing choices,
  changed fuel, pending substitutions, duplicate keys, invalid versions,
  additional fields and budget violations.

Expect 11 named axiom reports and eight kernel acknowledgements.
The build inputs still use the external checks in [local replay](reuse.md).
This format does not snapshot the complete build environment. A change
to a JSON input requires rebuilding its consumer. These tests do not
measure cross-build savings, editor reuse or full-module performance.
