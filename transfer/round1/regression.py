"""Reduced replays of the initial caller failures. Keep the original contracts."""
from argparse import ArgumentParser
from pathlib import Path

from attempt import claims
from inputs import E, ROOT, check, digest, identifier, materialize, read, write


def implicit_names(proof):
    # Some laws are never needed on the selected path. Rename *all* method
    # hypotheses uniformly. Keep the full type and verify the same dependencies.
    for name in ("actV", "testV", "actW", "testW"):
        proof = proof.replace("(" + name + " :", "(_" + name + " :")
    return proof


MINIMA = {
    "LagA": """#include "lag.hpp"
int main() {
  Lag x;
  x.sample(0);
  if (x.ready()) return 1;
  return 17;
}
""",
    "LagB": """#include "lag.hpp"
int main() {
  int reward = 23;
  Lag x;
  x.sample(0);
  if (!x.ready()) return reward;
  return 5;
}
""",
    "PairedStream24": """#include "window.hpp"
int main() {
  Lag a;
  Ticket b;
  a.sample(0);
  if (b.vacant() || !a.ready()) return 13;
  b.exchange(0);
  return 0;
}
""",
}


def replay(folder, producing, repaired):
    if producing:
        folder.mkdir()
        (folder/"archive").mkdir()
        materialize(folder/"archive/sources")
    info = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = info[info.index("private def dependencies"):info.index("/-- Coverage follows")]
    template = read(folder/"archive/sources/cases.json")
    results = {}
    for key, cpp in MINIMA.items():
        case, = [c for c in template["cases"] if c["id"] == key]
        source = folder/"archive/sources"/key/case["program"][2]
        if producing:
            source.write_text(cpp)
        check(source.read_text() == cpp, "changed reduction")
        proof = claims(case["family"], case["answer"])["Caller"]
        output = folder/"archive/proofs"/key
        if producing:
            output.mkdir(parents=True)
            (folder/key).mkdir()
        E.save_or_check(output/"Caller.lean", (implicit_names(proof) if repaired else proof).encode(), producing)
        case["groups"] = {m: g for m, g in case["groups"].items() if g["role"] in ("contract","client","control")}
        groups = E.proof_files(folder/"archive", case, {"Caller":"contract"})
        info = {"attempt":{"groups":{key:groups}}, "traversal":traversal}
        env = E.environment() if producing else None
        statuses = {}
        for mod, g in groups.items():
            if mod == "Library":
                continue
            out = folder/key/mod
            item = E.unit(out, mod, g, case, info, [], env)
            expected = "matched control" if mod == "Wrong" else "pass"
            marker = None
            if not repaired and mod == "Caller":
                if key == "LagA":
                    expected, marker = "unresolved obligation", 'atLoc := "lag_a.cpp:6:10" } 17'
                elif key == "LagB":
                    expected, marker = "unresolved obligation", '⊢ Local book.provider.ledger'
                else:
                    expected, marker = "unclassified failure", 'Variable name `testV` is not explicitly referenced'
            if not repaired and mod == "Wrong" and key.startswith("Lag"):
                expected, marker = "unexpected control outcome", "'change' tactic failed"
            check(expected == item["status"], f"{key}/{mod} expected {expected}, got {item['status']}")
            if marker:
                check(marker in (out/"proof.log").read_text(), f"changed diagnosis for {key}/{mod}")
            statuses[mod] = [item["status"], digest(out/"stages.json")]
        results[key] = statuses
    result = dict(engine=identifier(E.engine()), repaired=repaired, results=results)
    if producing:
        write(folder/"summary.json", result)
    check(E.same_json(read(folder/"summary.json"), result), "changed replay")
    print("Reduced callers", [(c, r["Caller"][0], r["Wrong"][0]) for c,r in results.items()])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("run","check"))
    parser.add_argument("directory", type=Path)
    parser.add_argument("--repaired", action="store_true")
    args = parser.parse_args()
    replay(args.directory.resolve(), args.action == "run", args.repaired)
