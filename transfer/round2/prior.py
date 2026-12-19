"""An open return through a second two-table interface."""
from argparse import ArgumentParser
from pathlib import Path
import sys

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))

import framework_evaluate as E
from framework_measure import check, read, write, digest


CPP = """#include "both.hpp"
int main() {
  RecordPair pair;
  Ticket ticket;
  pair.offer(7);
  pair.offer(11);
  if (ticket.vacant()) return pair.prior();
  return 1;
}
"""
INTRO = """import RecordModel
import TicketModel
import Program
import Theseus.Framework.Automatic.Together

namespace Transfer
open Theseus
"""
PARAMS = """{r : Framework.Automatic.Class.Realization Record.shape}
    {t : Framework.Automatic.Class.Realization Ticket.shape}
    (book : Framework.Automatic.Together program (Framework.Automatic.Class.table r)
      (Framework.Automatic.Class.table t))
    (start : Framework.Automatic.Class.DefaultCtor program r)
    (offer : Framework.Automatic.Class.IntCall program r Record.offer)
    (prior : Framework.Automatic.Class.Query program r Record.prior)
    (init : Framework.Automatic.Class.DefaultCtor program t)
    (_exchange : Framework.Automatic.Class.IntCall program t Ticket.exchange)
    (vacant : Framework.Automatic.Class.Query program t Ticket.vacant)"""
TYPE = """∀ {r : Framework.Automatic.Class.Realization Record.shape}
    {t : Framework.Automatic.Class.Realization Ticket.shape},
    Framework.Automatic.Together program (Framework.Automatic.Class.table r)
      (Framework.Automatic.Class.table t) →
    Framework.Automatic.Class.DefaultCtor program r →
    Framework.Automatic.Class.IntCall program r Record.offer →
    Framework.Automatic.Class.Query program r Record.prior →
    Framework.Automatic.Class.DefaultCtor program t →
    Framework.Automatic.Class.IntCall program t Ticket.exchange →
    Framework.Automatic.Class.Query program t Ticket.vacant →
    Framework.Automatic.Complete program 7"""
LOC = "prior.cpp:7:31"
REQ = ["Theseus.Framework.Automatic." + name for name in (
       "Run.innerCall", "Table.Operation.returning", "Table.Operation.liftWith",
       "Class.IntCall.invoke", "Class.Query.inspect", "Table.Destructor.sum", "Together.provider")]


def proof(wrong):
    head = "example" if wrong else "theorem caller"
    correction = "  change (7 : Int) = 8\n" if wrong else ""
    return (f"{INTRO}\n{head} {PARAMS} :\n    Framework.Automatic.Complete program {8 if wrong else 7} := by\n"
            f"  cpp_client\n{correction}end Transfer\n")


def replay(root, producing, repaired, *, src=None, engine=None):
    src = src or E.ROOT
    engine = engine or E.engine()
    check(not producing or (src == E.ROOT and engine == E.engine()), "wrong build")
    specs = src / "transfer/round1"
    files = {"both.hpp": b'#include "record_pair.hpp"\n#include "ticket.hpp"\n',
             "prior.cpp": CPP.encode(), "Wrong.lean": proof(True).encode()}
    for cls, header in [("Record","record_pair.hpp"), ("Ticket","ticket.hpp")]:
        files[cls+"Model.lean"] = (specs / cls.lower() / "Contract.lean").read_bytes()
        files[header] = (specs / cls.lower() / header).read_bytes()
    base = root / "archive"
    source, proofs = base / "sources/Prior", base / "proofs/Prior"
    if producing:
        source.mkdir(parents=True)
        proofs.mkdir(parents=True)
        (root / "Prior").mkdir()
    for name, data in files.items():
        E.save_or_check(source / name, data, producing)
    E.save_or_check(proofs / "Caller.lean", proof(False).encode(), producing)
    groups = dict(RecordModel=dict(role="contract"), TicketModel=dict(role="contract"),
                  Caller=dict(role="client", name="caller", judgment="complete", type=TYPE, requires=REQ),
                  Wrong=dict(role="control", expect=[f"case «{LOC}»", "7 = 8"]))
    case = dict(id="Prior", namespace="Transfer", groups=groups, answer=7,
                header=["Library", "library", "both.hpp"], program=["Program", "program", "prior.cpp"])
    graph = E.proof_files(base, case, {"Caller": "contract"})
    check(graph["Caller"]["closure"] == ["Program", "RecordModel", "TicketModel"], "unexpected imports")
    text = (src / "tests/LogicDependencies.lean").read_text()
    info = dict(attempt=dict(groups={"Prior":graph}),
                traversal=text[text.index("private def dependencies"):text.index("/-- Coverage follows")])
    env = E.environment() if producing else None
    result = {}
    for mod in ("Program", "RecordModel", "TicketModel", "Caller", "Wrong"):
        out = root / "Prior" / mod
        row = E.unit(out, mod, graph[mod], case, info, [], env)
        expected = "pass"
        if mod == "Wrong":
            expected = "matched control" if repaired else "unexpected control outcome"
        elif mod == "Caller" and not repaired:
            expected = "unresolved obligation"
        check(row["status"] == expected, f"{mod} expected {expected}, got {row['status']}")
        if expected != "pass":
            log = (out / "proof.log").read_text()
            check(row["stage"] == "proof" and row["stages"][-1]["returncode"] == 1
                  and not row["stages"][-1]["timeout"] and log.count("error:") == 1, "wrong failure")
            if repaired:
                check(f"case «{LOC}»" in log and "⊢ 7 = 8\n" in log, "wrong answer")
            else:
                check(f'atLoc := "{LOC}" }} "_ZNK10RecordPair5priorEv"' in log and
                      ("⊢ Framework.Automatic.Local book.provider.ledger program" if mod == "Caller" else
                       "  7 = 8\nis not definitionally equal to target\n  Framework.Automatic.Local") in log,
                      "wrong v2 diagnosis")
        result[mod] = [expected, digest(out / "stages.json")]
    report = dict(engine=E.engine_id(engine), repaired=repaired, units=result)
    if producing:
        write(root / "summary.json", report)
    check(E.same_json(read(root / "summary.json"), report), "wrong ledger")
    return report


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("action", choices=("run", "check"))
    ap.add_argument("directory", type=Path)
    ap.add_argument("--repaired", action="store_true")
    args = ap.parse_args()
    data = replay(args.directory.resolve(), args.action == "run", args.repaired)
    print("RecordPair/Ticket", data["units"]["Caller"][0], data["units"]["Wrong"][0], LOC)
