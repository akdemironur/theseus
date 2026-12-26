"""Run a full CLI matrix with a real compilation database and kernel replay."""
from pathlib import Path
import argparse
import json
import os
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[1]


class Program:
    def __init__(self, cli, root, code, entry):
        self.cli = cli
        self.cwd = root
        self.cwd.mkdir()
        cpp = self.cwd / "entry.cpp"
        cpp.write_text(code)
        clang = shutil.which("clang++-22") or shutil.which("clang++")
        (root / "compile_commands.json").write_text(json.dumps([dict(file=str(cpp),
            directory=str(root), arguments=[clang, "-std=c++20", "-c", str(cpp)])]))
        self.run("init")
        self.run("inspect", "--function", entry, "--target", "sample")
        self.run("generate")

    def run(self, *args):
        p = subprocess.run([self.cli, *args, "--json"], text=True, capture_output=True,
                           timeout=1000, cwd=self.cwd, env=dict(os.environ, LEAN_NUM_THREADS="1"))
        if p.returncode:
            info = json.loads(p.stdout)
            raise RuntimeError((args, info.get("message"), str(info.get("diagnostics"))[:1500],
                                str(info.get("log"))[:1100], p.stderr[:500]))
        return json.loads(p.stdout)

    def ask(self, tag, editable, data, status, cmd="repairability", options=()):
        (self.cwd / "r.json").write_text(json.dumps(data))
        selectors = [a for name in editable for a in ["--editable", name]]
        r = self.run(cmd, *selectors, "--request", "r.json", "--out", tag, *options)
        print(tag, r["status"], r.get("method"), r.get("cuts", []), flush=True)
        assert r["status"] == status, r
        for item in r.get("reports", [r]):
            if item["status"] == "unknown":
                assert "trust" not in item
                continue
            assert item["trust"]["replay"] == "empty-kernel"
            assert item["boundary"]["profile"] == "semantic"
            assert not item["boundary"]["missing"] and not item["boundary"]["outside"]
            folder = self.cwd / tag / item.get("bundle", ".")
            assert (folder / "Proof.lean").is_file()
            if item.get("candidateSource"):
                assert (folder / "candidate.cpp").is_file()
        return r


def example(args, expected, **kw):
    return dict(args=args, expected=expected, **kw)


def continuations(cli, root):
    m = Program(cli, root / "math", (here/"symbolic/expressions.cpp").read_text(), "process(int)")
    a = example([12], 16)
    r = m.ask("different-results", ["repair"], dict(cases=[a, example([102], 20)]), "impossible")
    assert r["method"] == "symbolic" and {w["required"] for w in r["conflict"]} == {8, 15}
    m.ask("nonintegral", ["repair"], dict(cases=[example([12], 15)]), "impossible")
    m.ask("same-response", ["repair"], dict(cases=[a, example([102], 13)]), "verified_repair")
    code = (here / "discovery/calls.cpp").read_text() + """
int dispatch(int x) {
    if (x == 0) return left(7);
    if (x == 1) return right(7);
    return twice(x);
}
"""
    c = Program(cli, root / "calls", code, "dispatch(int)")
    r = c.ask("twice", ["fix"], dict(cases=[example([5], 1)], returns=[0, 1]), "impossible")
    assert r["actions"] == [[0, []], [1, []]]
    a = example([1], 16)
    c.ask("multi", ["fix"], dict(cases=[a, example([7], 20, entry="left")], returns=[8, 15]), "impossible")
    c.ask("consistent", ["fix"], dict(cases=[a, example([7], 13, entry="left")], returns=[8, 15]), "verified_repair")
    c.ask("too-shallow", ["fix"], dict(cases=[example([5], 1)], returns=[0, 1]), "unknown",
          options=("--depth", "1"))
    t = Program(cli, root / "three", code, "except(int)")
    r = t.ask("joint", ["fix"], dict(cases=[example([x], 1) for x in range(3)],
                                     returns=[0, 1, 2]), "impossible")
    assert len(r["inputs"]) == 3


def memory(cli, root):
    code = (here / "memory/buffers.cpp").read_text()
    rows = [example([x], x) for x in range(2)]
    broken = code.replace("return bytes[1];", "return bytes[0];")
    p = Program(cli, root / "read", broken, "parse(int)")
    def read(count):
        return dict(cases=rows, memory=dict(regions=[dict(arg=0, count=count)]))
    assert p.ask("tag", ["payload"], read(1), "impossible")["inhabited"]
    assert "arg0[1]" in p.ask("message", ["payload"], read(2), "verified_repair")["candidateSource"]
    out = dict(arg=0, read=False, write=True)
    w = Program(cli, root / "write", code, "publish(int)")
    assert w.ask("blind", ["store"], dict(cases=rows, memory=dict(regions=[out]),
          actions=[dict(result=0, writes=[x]) for x in range(2)]), "impossible")["inhabited"]
    a = Program(cli, root / "alias", code.replace("*out = 7;", "*out = 6;"), "inspect(int)")
    a.ask("alias", ["store"], dict(cases=[example([0],77), example([1],57)],
          memory=dict(regions=[out, dict(arg=1)]),
          actions=[dict(result=x, writes=[7]) for x in (7,5)]), "verified_repair")
    for name in ["expired", "truncated"]:
        bad = Program(cli, root / name, code, name+"(int)")
        bad.ask(name, ["payload"], read(2), "unknown")


def requirements(cli, root):
    p = Program(cli, root / "bits", (here / "requirements/channel.cpp").read_text(), "route(int)")
    rows = [example([2],10), example([12],11), example([22],-12), example([32],11)]
    for n in (1, 2, 4):
        r = p.ask(f"bits{n}", ["repair"] if n > 1 else [], dict(cases=rows[:n]),
                  "minimum_information", cmd="requirements")
        assert r["bits"] == {1:0, 2:1, 4:2}[n] and len(r["encoder"]) == 2*n
        assert len(r["witnesses"]) == min(n, 3)
        assert r["sharedKey"] in [key for (key, _), _ in r["encoder"]]
    p.ask("missing-order", ["repair"], dict(cases=rows), "unknown",
          cmd="requirements", options=("--arity", "1"))
    p.ask("bypass", ["repair"], dict(cases=rows + [example([99],0)]), "unknown", cmd="requirements")


def localize(cli, root):
    p = Program(cli, root / "sites", """
int lower(int x) { return x % 2; }
int decode(int tag) { return tag; }
int job(int x) { return decode(lower(x)); }
""", "job(int)")
    rows = [example([0],0),example([2],1)]
    r = p.ask("upstream", [], dict(cases=rows, returns=[0,1]), "analyzed", cmd="localize")
    assert len(r["reports"]) == 4 and len(r["mandatory"]) == 1
    assert r["mandatory"][0].endswith("5loweri")
    assert [item["status"] for item in r["reports"]].count("impossible") == 2
    assert any(item.get("requiredKeys") == r["mandatory"] for item in r["reports"])
    r = p.ask("mixed", ["lower","decode"], dict(cases=rows), "analyzed", cmd="localize")
    assert not r["complete"] and len(r["mandatory"]) == 1 and r["mandatory"][0].endswith("5loweri")
    assert any(item.get("method") == "direct" for item in r["reports"])
    r = p.ask("bounded", ["lower","decode"], dict(cases=rows,returns=[0,1]),
              "analyzed", cmd="localize", options=("--nodes","1"))
    assert not r["mandatory"] and all(item["status"] == "unknown" for item in r["reports"])
    q = Program(cli, root / "both", (here / "discovery/calls.cpp").read_text(), "pair(int)")
    r = q.ask("need-both", ["fix","other"], dict(cases=[example([5],2)],returns=[0,1]),
              "analyzed", cmd="localize")
    assert r["reports"][-1]["requiredKeys"] == r["mandatory"] and len(r["mandatory"]) == 2
    r = q.ask("either", ["fix","other"], dict(cases=[example([2],1)],returns=[0,1]),
              "analyzed", cmd="localize")
    assert not r["mandatory"] and r["reports"][0]["status"] == "impossible"
    r = q.ask("already", ["fix"], dict(cases=[example([5],0)]), "analyzed", cmd="localize")
    assert not r["mandatory"] and r["reports"][0]["unchanged"]


if __name__ == "__main__":
    suites = dict(continuations=continuations, memory=memory, requirements=requirements, localize=localize)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, default=repo/".lake/build/bin/theseus")
    parser.add_argument("--only", choices=suites)
    parser.add_argument("--out", type=Path)
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        directory = (options.out or Path(work)).resolve()
        directory.mkdir(exist_ok=True)
        for suite, fn in suites.items():
            if not options.only or options.only == suite:
                fn(options.cli.resolve(), directory)
