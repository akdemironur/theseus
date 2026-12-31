# Replaying earlier studies

The published experiments share translated programs, tactics, tests and manifests. They use a separate Lake package pinned at `fe4cee39cd5c8c4568048d37e15b8c733781ac5e`. The pin preserves the whole source tree, including the original negative controls, unsuccessful attempts, vendored code, licenses and documents. A full Git clone contains it locally. A source download or a shallow clone may lack that history.

From the top of a full clone, choose a new destination and run

```sh
python3 research/export.py ../theseus-studies
cd ../theseus-studies
lake build
(cd core && lake build)
.lake/build/bin/theseus install "$PWD/.lake/study-sdk"
.lake/study-sdk/bin/theseus doctor
python3 -B tests/terminal/search_locks.py "$PWD/.lake/study-sdk"
```

The export checks the Git tree and its original SHA-256 manifest before use. The SDK there includes the former contract catalog, query, transform, replay, inference and repair tools. Keep each proof with its matching SDK. For example, the early search proofs import ScalarInfer. The current build uses explicit loop proofs.

Run `CLANGXX=clang++-22 bash scripts/check.sh` in that package for the full research suite. Start from its README and the original guides in docs for each study. Use the Clang and Linux environment in its workflow for byte comparisons that include compiler banners and system header receipts. The integration jobs in this repository check out the pin separately and run all the original default, installed and research steps with their own inputs.

The historical articles on grouping, operand order and parentheses still link to the sources from that revision. Their staged assets and downloads have separate checks in tests/pages.py.
