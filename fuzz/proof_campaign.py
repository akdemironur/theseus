"""One-off Ephyra program and proof comparisons. See fuzz/README.md."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass
from hashlib import sha256
from itertools import groupby
import json
import os
from pathlib import Path
import re
from shlex import quote
import shutil
import subprocess
import sys
from tempfile import mkdtemp

import proof_dynamic
import proof_fifo
import proof_guard
import proof_list
import proof_loop
import proof_mini
import proof_history
import proof_queue
import proof_refarray
import proof_reverse
import proof_ring
import proof_scalar
import proof_search
import proof_unique

ROOT = Path(__file__).resolve().parents[1]
BASELINE_FAMILIES = ("reference", "branch", "framed", "loop", "guard")
LIBRARY = {"reverse": proof_reverse.Reverse, "queue": proof_queue.Queue, "dynamic": proof_dynamic.Dynamic,
           "unique": proof_unique.Unique, "list": proof_list.IntList, "search": proof_search.Search,
           "ring": proof_ring.Ring, "refarray": proof_refarray.RefArray, "mini": proof_mini.Mini,
           "history": proof_history.History, "fifo": proof_fifo.Fifo}
HEADERS = {"queue": proof_queue.HEADER, "dynamic": proof_dynamic.HEADER,
           "unique": proof_unique.HEADER, "list": proof_list.HEADER, "search": proof_search.HEADER,
           "ring": proof_ring.HEADER, "refarray": proof_refarray.HEADER, "mini": proof_mini.HEADER,
           "history": proof_history.HEADER, "fifo": proof_fifo.HEADER}
FAMILIES = BASELINE_FAMILIES + tuple(LIBRARY)
BINARY = Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "fuzz/target")).resolve() / "debug/examples/proofs"
BOUNDARIES = {
    "fifo": [(0, 0, 1), (1, 1, 1), (0, 2, 3), (1, 0, 1), (41, 20, 2), (83, 20, 3)],
    "reference": [(1, 2, 1), (3, 20, 7)],
    "branch": [(0, 2, 3), (1, 2, 1), (2, 20, 2)],
    "framed": [(1, 2, 1), (2, 20, 7)],
    "loop": [(0, 0, 0), (1, 0, 1), (0, 249, 3), (1, 249, 3)],
    "guard": [(0, 1, 0), (0, 126, 0)],
    "search": [(0, 0, 12), (1, 0, 2), (2, 0, 9), (3, 228, 104),
               (4, 1, 27), (5, 1, 7), (6, 228, 79), (7, 228, 79)],
    "list": [(0, 0, 1), (1, 230, 8), (2, 42, 0), (3, 5, 2)],
    "history": [(0, 0, 0), (37, 4, 8), (90, 63, 7), (255, 63, 63)],
    "mini": [(0, 0, 0), (11, 63, 1), (20, 7, 63), (255, 63, 63)],
    "unique": [(0, 0, 0), (3, 240, 7), (4, 30, 0), (5, 240, 7)],
    "dynamic": [(11, 1, 0), (2, 17, 1), (0, 240, 2), (4, 20, 3), (7, 32, 4), (2, 5, 5)],
    "ring": [(0, 0, 1), (4, 240, 4), (1, 27, 1), (6, 5, 3), (3, 240, 4)],
    "refarray": [(0, 0, 0), (13, 1, 240), (22, 7, 40), (171, 239, 10), (255, 240, 240)],
    "queue": [(0, 123, 1), (15, 10, 2), (20, 1, 4), (73, 0, 3), (175, 240, 4)],
    "reverse": [(8, 0, 0), (2, 1, 1), (5, 20, 2), (1, 240, 3), (3, 170, 4)],
}


def checked(*cmd, cwd=ROOT, env=None):
    return subprocess.check_output(cmd, cwd=cwd, env=env, text=True, timeout=180)


def write(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


@dataclass(frozen=True)
class Case:
    family: str
    shape: int
    n: int
    k: int

    def library(self):
        return LIBRARY[self.family](self.shape, self.n, self.k)

    def render(self, what, baseline=False):
        if self.family in LIBRARY:
            return getattr(self.library(), what)()
        if self.family == "guard":
            return getattr(proof_guard, what)(self.n)
        if self.family == "loop":
            kw = {"baseline": baseline} if what == "proof" else {}
            return getattr(proof_loop, what)(self.n, self.k, bool(self.shape), **kw)
        return getattr(proof_scalar, what)(self.family, self.shape, self.n, self.k)

    def spec(self):
        # Compute using mathematical integers before translation or execution.
        f, s, n, k = self.family, self.shape, self.n, self.k
        if f in LIBRARY:
            return self.render("spec")
        if f == "guard":
            if s or k or n == 40 or not 1 <= n <= 126:
                raise ValueError(self)
            return dict(domain="1 <= x <= 126, x != 40", inputs=[n], post=n,
                        exits={"caught": n+1, "returned": n+1}, entries=1,
                        frame="live x restored before resumption, i = 2",
                        allowed=[2*n-1, 2*n+3])
        if f == "loop":
            if not (s in (0, 1) and 0 <= n <= 249 and 0 <= k <= 3
                    and n+k <= 2147483647 and n+2*k <= 255):
                raise ValueError(self)
            return dict(domain="Fits x, k, x+k and x+2*k, k >= 0", inputs=[n, k],
                        post=n+k, returned=n+k, frame=k, allowed=[n+2*k])
        proof_scalar.check(f, s, n, k)
        if f == "branch":
            x = n + k % 3 - 1
            y = x+k if x < n else x-1
            return dict(domain="0 <= x <= 100", threshold=n, inputs=[x], post=y,
                        returned=2*y, allowed=[y + 2*y])
        inputs = [n, n+k] if f == "framed" else [n]
        returned = [x+k-1 for x in inputs]
        frame = k if f == "framed" else 0
        post = inputs[-1]+k
        return dict(domain=f"Fits x and x+{k}", inputs=inputs, post=post, returned=returned,
                    frame=frame if f == "framed" else None, allowed=[sum(returned)+post+frame])

    def structure(self):
        keywords = {"int", "return", "if", "else", "while", "throw", "catch", "try", "struct"}
        if self.family == "search":
            keywords.update(("pointer_index", "cursor_index", "unsigned"))
        if self.family == "fifo":
            keywords.update(("first", "second", "put", "take"))
        if self.family == "history":
            keywords.update(("reserve", "reserve_move", "clear", "size", "capacity"))
        if self.family == "refarray":
            keywords.update(("Tracked", "x", "y", "exchange_ends"))
        return re.sub(r'\w+', lambda m: m[0] if m[0] in keywords else "N" if m[0].isdigit()
                      else "v", " ".join(self.render("source").split()))

    def candidates(self):
        return stream("shrink", self.family, self.shape, self.n, self.k)


def stream(action, family, *args, env=None):
    lines = checked(BINARY, action, family, *map(str, args), env=env).splitlines()
    return [Case(family, *map(int, line.split())) for line in lines]


def generator_checks(env):
    # Change the actual spellings, keeping every definition and use paired.
    # Collapsing two IDs must change the normalized tree.
    sys.path.insert(0, str(ROOT / "scripts"))
    from fixtures import alpha_rename
    first = '"0xAA" "0xBB" "0xAA" "case.cpp:1:2"'
    renamed = '"0x23" "0xAB" "0x23" "case.cpp:1:2"'
    if (alpha_rename(first) != alpha_rename(renamed)
            or alpha_rename(first) == alpha_rename(renamed.replace("0x23", "0xAB"))):
        raise ValueError("inconsistent declaration identities")
    for family in FAMILIES:
        checked(BINARY, "check", family, env=env)
        samples = stream("draw", family, env=dict(env, EPHYRA_TESTS="128", EPHYRA_SEED="8731209"))
        if len({c.structure() for c in samples}) < dict(guard=1, loop=2).get(family, 4):
            raise ValueError(f"low structural diversity in {family}")
        if len({c.render("source") for c in samples}) < 32:
            raise ValueError(f"low source diversity in {family}")
        if family == "branch" and {c.k % 3 for c in samples} != {0, 1, 2}:
            raise ValueError("missing threshold position")
        if family == "ring":
            if ({c.shape for c in samples} != set(range(8))
                    or {c.k for c in samples} != {1, 2, 3, 4}):
                raise ValueError("missing capacity, insertion direction or overwrite count")
        if family == "queue":
            layouts = {(c.library().capacity, c.library().first, c.library().observe_size)
                       for c in samples}
            transitions = {(op["push"] is None, op["accepted"]) for c in samples
                           for op in c.spec()["operations"]}
            if len(layouts) != 12 or len(transitions) != 4:
                raise ValueError("missing queue layout or operation outcome")
        if family == "fifo":
            proof_fifo.diversity([c.library() for c in samples])
            # Synthetic control. Refute a deterministic final size while
            # preserving an initial push that overlaps the other worker's pop.
            c = Case("fifo", 83, 20, 3)
            while True:
                smaller = [d for d in c.candidates() if len(d.spec()["allowed"]) > 1]
                if not smaller:
                    break
                for d in smaller:
                    if (d.shape + d.n + d.k >= c.shape + c.n + c.k or
                            not d.library().scripts[0][0] or d.library().scripts[1][0] or
                            any(s["picks"][:2] != [0, 1] for s in d.spec()["schedules"])):
                        raise ValueError("lost overlapping push/pop during reduction")
                c = smaller[0]
            if c != Case("fifo", 1, 0, 1) or c.spec()["allowed"] != [0, 1]:
                raise ValueError("incomplete FIFO control reduction")
        if family == "reverse" and ({c.shape for c in samples} != set(range(10))
                                    or {c.k for c in samples} != set(range(5))):
            raise ValueError("missing reverse layout or length")
        if family == "refarray":
            records = [c.spec() for c in samples]
            if (len({r["selection"] for r in records}) != 4
                    or len({tuple(r["middle"]) for r in records}) != 5
                    or {r["calls"] for r in records} != set(range(4))
                    or {r["index"] for r in records} != set(range(4))):
                raise ValueError("missing reference type, extent, alias or call pattern")
        if family == "history":
            records = [c.spec() for c in samples]
            methods = {name for r in records for name, _ in r["ops"]}
            if (methods != {"reserve", "reserve_move", "size", "capacity", "clear"}
                    or {r["catches"][0][0] for r in records} != {0, 1}
                    or {r["sizes"][-1] for r in records} != {0, 2}
                    or {r["sizes"].count(0) > 1 for r in records} != {False, True}
                    or {len(set(r["capacities"])) for r in records} != {3, 4}):
                raise ValueError("missing growth, caught length, clear or observation pattern")
        if family == "mini":
            records = [c.spec() for c in samples]
            if (len({(r["copies"], r["placeholders"], r["index"]) for r in records}) != 8
                    or {len(r["extra"]) for r in records} != set(range(4))
                    or {r["capacity"] for r in records} != {5, 8}
                    or {r["request"] for r in records} != set(range(3, 7))):
                raise ValueError("missing failure prefix, alias, capacity or reserve count")
        if family == "search":
            records = [c.spec() for c in samples]
            types = {(r["selection"],r["mode"]) for r in records}
            if (len(types) != 8 or not any(r["first"] == r["last"] for r in records)
                    or not any(r["inputs"][r["first"]:r["last"]].count(r["key"]) > 1 for r in records)
                    or not any(r["first"] == r["allowed"][0] < r["last"] for r in records)
                    or not any(r["first"] < r["allowed"][0] == r["last"]-1 for r in records)
                    or not any(r["first"] < r["allowed"][0] == r["last"] for r in records)):
                raise ValueError("missing search selection, endpoint, repeat or miss")
        if family == "list" and ({c.shape for c in samples} != set(range(4))
                                 or {c.k for c in samples} != set(range(9))):
            raise ValueError("missing list reversal, reuse or equal payload")
        if family == "unique" and ({c.shape for c in samples} != set(range(6))
                                   or {c.k for c in samples} != set(range(8))):
            raise ValueError("missing ownership transfer or equal payload")
        if family == "dynamic" and ({c.shape for c in samples} != set(range(12))
                                    or {c.k for c in samples} != set(range(6))):
            raise ValueError("missing dynamic array layout or length")
        if family == "loop" and {(c.shape, c.k) for c in samples} != {
                (s, k) for s in range(2) for k in range(4)}:
            raise ValueError("missing loop boundary")
        for c in samples + [Case(family, *args) for args in BOUNDARIES[family]]:
            if not all(0 <= n <= 255 for n in c.spec()["allowed"]):
                raise ValueError(c)
            if family in FAMILIES[:3] and c.spec()["allowed"] != [
                    proof_scalar.answer(family, c.n, c.k)]:
                raise ValueError(c)
        for i in (0, 19, 127):
            replay = stream("draw", family, env=dict(env, EPHYRA_TESTS="0", EPHYRA_REPLAY=f"8731209:{i}"))
            if replay != [samples[i]]:
                raise ValueError(f"replay mismatch {family} {i}")
            for smaller in samples[i].candidates():
                smaller.spec()
                if family == "fifo":
                    original = samples[i]
                    before = [bool(s[0]) for s in original.library().scripts]
                    after = [bool(s[0]) for s in smaller.library().scripts]
                    if (before != after or smaller.shape + smaller.n + smaller.k >=
                            original.shape + original.n + original.k):
                        raise ValueError(smaller)
                elif smaller.shape != samples[i].shape or smaller.n+smaller.k >= samples[i].n+samples[i].k:
                    raise ValueError(smaller)
        print(f"{family} generator, shrinker, diversity and replay passed", flush=True)


def draws(family):
    seed = int(os.environ.get("EPHYRA_SEED", 20261218))
    tests = int(os.environ.get("EPHYRA_TESTS", 6))
    ids = [("draw", f"{seed}:{i}") for i in range(tests)]
    if replay := os.environ.get("EPHYRA_REPLAY"):
        ids.insert(0, ("replay", replay))
    return [(kind, point, c) for (kind, point), c in
            zip(ids, stream("draw", family), strict=True)]


def translate(folder, negative, link=(), nested=()):
    # The production importer retains 'case.cpp' independently of the seed.
    for name in (".lake", "lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        (folder / name).symlink_to(ROOT / name)
    cmd = [os.environ["THESEUS"], "import", "case.cpp", "Program.lean",
           "--name", "Campaign.program", *link]
    checked(*cmd, "--write", cwd=folder)
    src, program = folder / "case.cpp", folder / "Program.lean"
    cpp, lean = src.read_text(), program.read_text()
    if sha256(cpp.encode()).hexdigest() not in lean or any(token not in lean for token in
            ('"case.cpp:', '"d0"', "LValueToRValue", ".lvalue", ".prvalue", "nonThrowing :=")):
        raise ValueError("incomplete translation")
    checked(*cmd, cwd=folder)
    if link:
        header = folder / link[1]
        if sha256(header.read_bytes()).hexdigest() not in lean:
            raise ValueError("linked translation missing header digest")
    for path in nested:
        if sha256(path.read_bytes()).hexdigest() not in lean:
            raise ValueError(f"linked translation missing digest for {path}")
    if "--instantiate" in link:
        selection = folder / link[link.index("--instantiate") + 1]
        if sha256(selection.read_bytes()).hexdigest() not in lean:
            raise ValueError("linked translation missing selection digest")
    if negative:
        edits = [(src, cpp + "// new revision\n"), (program, lean.replace('"d0"', '"d999"', 1))]
        if link:
            edits.append((header, header.read_text() + "// new header revision\n"))
        edits.extend((path, path.read_text() + "// new nested revision\n") for path in nested)
        if "--instantiate" in link:
            edits.append((selection, selection.read_text() + "// new selection revision\n"))
        for path, edited in edits:
            original = path.read_text()
            path.write_text(edited)
            try:
                check = subprocess.run(cmd, cwd=folder, text=True, capture_output=True, timeout=90)
                if (check.returncode != 1 or not check.stderr.startswith("Missing or stale translation ")
                        or path.read_text() != edited):
                    raise ValueError(f"unexpected importer response {check}")
            finally:
                path.write_text(original)
    return lean


def execute(folder, allowed, record, nodes=500000, link=()):
    if not allowed or not all(0 <= x <= 255 for x in allowed):
        raise ValueError("outside byte comparison")
    fixed = checked(os.environ["THESEUS"], *link, "case.cpp", cwd=folder)
    if record["case"]["family"] in ("mini", "history"):
        history = subprocess.run([os.environ["THESEUS"], "--allocations", *link, "case.cpp"],
                                 cwd=folder, capture_output=True, text=True, timeout=30)
        record["allocations"] = history.stderr
        if history.returncode or history.stdout != fixed:
            raise ValueError(f"unexpected growth execution {history}")
        proof_mini.observe(record["spec"]["schedule"], history.stderr)
    if "inventory" in record["spec"]:
        history = subprocess.run([os.environ["THESEUS"], "--allocations", *link, "case.cpp"],
                                 cwd=folder, capture_output=True, text=True, timeout=30)
        record["allocations"] = history.stderr
        rows = history.stderr.splitlines()
        if (history.returncode or history.stdout != fixed or not rows
                or rows.pop() != "allocation boundary 0"):
            raise ValueError(f"unexpected ownership boundary {history}")
        acquired = []
        for row, (action, i) in zip(rows, record["spec"]["inventory"], strict=True):
            match = re.fullmatch(rf"allocation {action} ([1-9][0-9]*) single 1", row)
            if not match:
                raise ValueError(f"unexpected ownership event {row}")
            if action == "acquire":
                if match[1] in acquired:
                    raise ValueError(f"reused allocation {row}")
                acquired.append(match[1])
            if acquired[i] != match[1]:
                raise ValueError(f"unexpected ownership identity {row}")
    if "events" in record["spec"]:
        history = subprocess.run([os.environ["THESEUS"], "--allocations", *link, "case.cpp"],
                                 cwd=folder, capture_output=True, text=True, timeout=30)
        record["allocations"] = history.stderr
        # Identify the released block by its first acquisition, independent
        # of temporary block numbers. Reject any extra events or diagnostics.
        match = re.fullmatch(r"allocation acquire ([1-9][0-9]*) array ([0-9]+)\n"
                             r"allocation release \1 array \2\nallocation boundary 0\n",
                             history.stderr)
        if (history.returncode or history.stdout != fixed or not match
                or [["acquire", "array", int(match[2])], ["release", "array", int(match[2])],
                    ["boundary", 0]] != record["spec"]["events"]):
            raise ValueError(f"unexpected allocation history {history}")
    ring = record["case"]["family"] == "ring"
    coalesced = ring or record["case"]["family"] in ("refarray", "mini", "history")
    search = ["--coalesce"] if coalesced else []
    fuel = {"ring": 5000, "mini": 10000, "history": 10000}.get(record["case"]["family"], 2000)
    record.update(coalesced=coalesced, fuel=fuel)
    result = subprocess.run([os.environ["THESEUS"], "--all", *search, "--nodes", str(nodes),
                             "--fuel", str(fuel), *link, "case.cpp"], cwd=folder,
                            capture_output=True, text=True, timeout=30)
    record.update(nodes=nodes, fixed=fixed, search=result.stdout, search_status=result.returncode,
                  diagnostics=result.stderr)
    flags = ["-I" + proof_ring.INCLUDE] if ring else []
    native = list(map(int, checked(BINARY, "native", "case.cpp", *flags, cwd=folder).splitlines()))
    record["native"] = native
    if result.returncode == 6:
        raise ValueError("inconclusive search")
    expected = [f"ok {n}" for n in allowed]
    lines = result.stdout.splitlines()
    if (result.returncode or result.stderr or lines[:1] != ["complete"]
            or sorted(lines[1:]) != sorted(expected) or fixed not in [v+"\n" for v in expected]
            or len(native) != 4 or not set(native) <= set(allowed)):
        raise ValueError(f"execution comparison {record}")


def client(c, program, baseline):
    if c.family == "fifo":
        return c.render("proof")
    extra = {"guard": "import GuardFamily\n", "loop": "import Theseus.Logic.LoopClient\n"}
    if c.family == "history":
        program = ("import HistoryOpen\nimport Theseus.Library.Mini.Implementation\n"
                   "import Theseus.Logic.Normal\n")
    if c.family == "mini":
        program = ("import MiniOpen\nimport Theseus.Library.Mini.Implementation\n"
                   "import Theseus.Logic.Normal\n")
    if c.family == "refarray":
        program = ("import RefarrayOpen\nimport Theseus.Library.RefArray.Construction\n"
                   "import Theseus.Logic.Normal\n")
    if c.family == "ring":
        program = ("import RingOpen\nimport Theseus.Library.Ring.EndRule\n"
                   "import Theseus.Library.Ring.Recovery\nimport Theseus.Logic.Normal\n")
    if c.family == "search":
        program = ("import SearchOpen\nimport Theseus.Library.Search.Implementation\n"
                   "import Theseus.Logic.Normal\n")
    if c.family == "list":
        program = ("import ListOpen\nimport Theseus.Library.IntList.Implementation\n"
                   "import Theseus.Library.Dynamic.EventWitness\nimport Theseus.Logic.Normal\n")
    if c.family == "unique":
        program = ("import UniqueOpen\nimport Theseus.Library.Unique.Implementation\n"
                   "import Theseus.Library.Unique.EventWitness\nimport Theseus.Logic.Normal\n")
    if c.family == "dynamic":
        program = ("import DynamicOpen\nimport Theseus.Library.Dynamic.Link\n"
                   "import Theseus.Library.Dynamic.EventWitness\n")
    if c.family == "queue":
        program = "import QueueOpen\nimport Theseus.Library.Queue.Implementation\n"
    if c.family == "reverse":
        program = "import ReverseOpen\nimport Theseus.Library.Reverse.Body\n"
    return ("import Theseus.Logic\n" + extra.get(c.family, "") + program
            + "\nnamespace Campaign\nopen Theseus Theseus.Logic\n"
            + (ROOT / "fuzz/Normal.lean").read_text()
            + c.render("proof", baseline) + "\nend Campaign\n")


def audit(c, controls, allocations):
    # Reuse the transitive traversal, including types, opaque proof values,
    # constructors and the original axiom allowlist.
    checks = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = checks[checks.index("private def dependencies"):checks.index("/-- A public tactic")]
    tests = (ROOT / "fuzz/ProofAudit.lean").read_text()
    text = tests
    if c.family == "fifo":
        text += c.library().audit(controls)
        screen(text)
        return ("import Client\nimport Theseus.Logic\nimport Lean\nopen Lean Theseus Theseus.Logic\n" + traversal + text)
    # Tie proof types to the independent prediction, even if the renderer
    # changes both verified and its witness.
    allowed = c.spec()["allowed"]
    post = " ∨ ".join(f"z = {z}" for z in allowed)
    text += f"""
namespace Campaign
example : VerifiedMain program (fun z => {post}) (fun _ => False) := verified
#check inhabited
#check admissible
"""
    for i, n in enumerate(allowed):
        text += f"example : OutcomeOf program (.normal {n}) := witness{2 if i else ''}\n"
    if c.family == "history":
        caps = json.dumps(c.spec()["capacities"])
        text += f"example : lines.scanl Theseus.Library.Mini.History.update 2 = {caps} := prefixes\n"
        text += proof_mini.sample_proof(c.spec()["schedule"], allocations)
    if c.family == "mini":
        counts = [d for _, d in c.spec()["catches"]]
        text += f"example : [scenario.afterCopy,scenario.afterMove] = {counts} := counts\n"
        text += proof_mini.sample_proof(c.spec()["schedule"], allocations)
    if c.family == "refarray":
        text += f"example : states = {json.dumps(c.spec()['states'])} := prefixes\n"
        text += f"example : file.tail.cost = {c.spec()['private_slots']} := cost\n"
    if c.family == "ring":
        text += f"""example :
    valuesPushed.scanl (Theseus.Library.Ring.Model.window capacityN) [] =
      [] :: {c.spec()["windows"]} := prefixes
"""
    if c.family in ("unique", "list"):
        text += f"example : {c.library().projection()} := disposal\n"
    if c.family == "dynamic":
        extent = len(c.spec()["inputs"])
        text += f"""
example : ∃ j, AllocationTrace.Projection program .all (initial program)
    [.acquire ⟨j,true,{extent}⟩, .release ⟨j,true,{extent}⟩, .boundary []]
    (.final (.normal {allowed[0]})) := disposal
"""
    if c.family == "branch":
        text += "#check both_arms\n"
    text += "set_option maxHeartbeats 4000000\nset_option maxRecDepth 32768\n"
    for name, probe in controls.items():
        text += f"\n-- Single mutation: {name}\n" + probe
    for name in re.findall(r"^theorem (\w+)", text, re.M):
        text += f"#print axioms {name}\n"
    screen(text)
    model = "import Theseus.Library.Dynamic.InventoryWitness\n" if c.family in ("mini", "history") else ""
    return ("import Client\n" + model + "import Lean\nopen Lean Theseus Theseus.Logic\n" + traversal
            + text + "\nend Campaign\n")


def screen(content):
    if re.search(r"\b(sorry|sorryAx|admit|partial|unsafe|axiom|native_decide|implemented_by|"
                 r"ofReduceBool|ofReduceNat)\b", content):
        raise ValueError("forbidden shortcut in generated Lean")


def lean(root, folder, name, content, support):
    path = folder / (name+".lean")
    path.write_text(content)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [folder, support])))
    proc = subprocess.run(["lake", "env", "lean", "-j1", "-R", folder, "-o",
                           path.with_suffix(".olean"), path], cwd=root, text=True, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=240)
    path.with_suffix(".log").write_text(proc.stdout)
    return proc


def verify(c, program, folder, root, support, baseline, controls, allocations=None):
    folder.mkdir()
    if c.family in LIBRARY:
        name = c.family.capitalize() + "Open"
        source = c.library().open_client(program)
        screen(source)
        opened = lean(root, folder, name, source, support)
        if opened.returncode != 0:
            raise ValueError(f"{folder}/{name}.log\n{opened.stdout[:2000]}")
    proof = client(c, program, baseline)
    screen(proof)
    result = lean(root, folder, "Client", proof, support)
    if result.returncode != 0:
        # Only these pre-repair proof obligations are reducible. A timeout,
        # import failure, parse failure or different obligation aborts the run.
        log = result.stdout
        if baseline and result.returncode == 1 and log.count("error:") == 1:
            if c.family == "loop" and all(token in log for token in
                    ("Type mismatch", 'RefSpec program "bump"', 'RefEffect program (refName "bump")')):
                return "loop: RefSpec vs RefEffect"
            if c.family in ("reference", "framed") and c.shape == 1 and (
                    "Source.Reads" in log and '"++" true' in log and "Fits (" in log):
                return "cpp_return: postfix read"
        raise ValueError(f"{folder}/Client.log\n{log[:2000]}")
    result = lean(root, folder, "Audit", audit(c, controls, allocations), support)
    if result.returncode != 0:
        raise ValueError(f"{folder}/Audit.log\n{result.stdout[:2000]}")
    for deps in re.findall(r"depends on axioms: \[(.*?)\]", result.stdout):
        if set(deps.split(", ")) - {"Classical.choice", "propext", "Quot.sound"}:
            raise ValueError(deps)
    return "pass"


def exercise(base, old, case, controls, info):
    base.mkdir()
    info.update(case=asdict(case), spec=case.spec(), structure=case.structure(), controls=[])
    try:
        cpp = case.render("source")
        (base/"case.cpp").write_text(cpp)
        info.update(sha256=sha256(cpp.encode()).hexdigest(), stage="translation")
        link, nested = (), []
        if case.family in HEADERS:
            if case.family == "ring":
                proof_ring.pin(ROOT)
            header = HEADERS[case.family]
            path = base / header
            path.parent.mkdir(parents=True)
            shutil.copy2(ROOT / header, path)
            info["header_sha256"] = sha256(path.read_bytes()).hexdigest()
            link = ("--link", header)
            if case.family == "fifo":
                link += proof_fifo.EXTERNAL
            if case.family == "refarray":
                info["nested_sha256"] = {}
                for name in proof_refarray.NESTED:
                    shutil.copy2(ROOT / name, base / name)
                    nested.append(base / name)
                    info["nested_sha256"][name] = sha256((base / name).read_bytes()).hexdigest()
                link += ("--include", proof_refarray.INCLUDE)
            if case.family in ("search", "ring"):
                selection = (proof_ring if case.family == "ring" else proof_search).SELECTION
                (base / selection).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(ROOT / selection, base / selection)
                info["selection_sha256"] = sha256((base / selection).read_bytes()).hexdigest()
                include = (proof_ring.INCLUDE if case.family == "ring"
                           else str(path.parent.relative_to(base)))
                link += ("--include", include, "--instantiate", selection)
        test_import = controls and (case.family == "reference" or case.family in LIBRARY)
        program = translate(base, test_import, link, nested)
        if test_import:
            info["controls"].extend(["stale_source", "edited_id"])
            if link:
                info["controls"].append("stale_header")
            info["controls"].extend("stale_" + path.stem for path in nested)
            if "--instantiate" in link:
                info["controls"].append("stale_selection")
        info.update(stage="execution")
        # A second traversal after clear and reuse reaches the same answers
        # through many operand orders. Still require complete exploration.
        nodes = 100_000_000 if case.family == "list" else (
            10_000_000 if case.family in LIBRARY else 500_000)
        if case.family in ("refarray", "ring", "mini", "history"):
            nodes = 500_000
        if case.family == "fifo":
            case.library().execute(base, ROOT, BINARY, checked, info)
        else:
            execute(base, info["spec"]["allowed"], info, nodes, link)
        if old:
            info.update(stage="before")
            info["before"] = verify(case, program, base/"before", old, base.parent/"old",
                                    True, {})
        info.update(stage="positive and controls")
        probes = case.render("controls") if controls else {}
        info["after"] = verify(case, program, base/"after", ROOT, base.parent/"new", False, probes,
                               info.get("allocations"))
        info["controls"].extend(probes)
        info.update(stage="complete", witnesses=len(info["spec"]["allowed"]))
        print(base.name, case, info.get("before", "-"), "→ pass", info["controls"], flush=True)
    except Exception as error:
        info["error"] = str(error)
        raise
    finally:
        write(base / "manifest.json", info)


def shrink(work, old, original, record):
    signature = record["before"]
    if signature == "pass":
        raise ValueError("no baseline proof failure to minimize")
    history, current = [], original
    reduced = f"000-{original.family}"
    while True:
        for smaller in current.candidates():
            # Re-render, re-import, recheck the fixed/model/native results,
            # re-run both proof clients and audit the positive partner.
            attempt = dict(replay=record["replay"], versions=record["versions"])
            name = f"candidate-{len(history)}"
            exercise(work/name, old, smaller, False, attempt)
            history.append((name, attempt["case"], attempt["before"]))
            if attempt["before"] == signature:
                current = smaller
                reduced = name
                break
        else:
            break
    write(work/"minimum.json", dict(original=asdict(original), reduced=asdict(current),
          original_dir=f"000-{original.family}", reduced_dir=reduced,
          stage="before", signature=signature, candidates=history, command=record["replay"],
          versions=record["versions"]))


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("property", nargs="?", choices=FAMILIES)
    p.add_argument("--before", type=Path, help="built pre-repair checkout")
    p.add_argument("--shrink", action="store_true", help="reduce one replay against --before")
    p.add_argument("--boundaries", action="store_true", help="include fixed edge cases")
    p.add_argument("--check", action="store_true", help="only check generators and replays")
    p.add_argument("--jobs", type=int, default=1)
    args = p.parse_args()
    work = Path(mkdtemp(prefix="theseus-proofs-")).resolve()
    print(work, flush=True)
    old = args.before.resolve() if args.before else None
    os.environ.setdefault("LEAN_NUM_THREADS", "1")
    os.environ["EPHYRA_REGRESSIONS_DIR"] = str(work/"regressions")
    (work/"regressions").mkdir()
    checked("cargo", "build", "--locked", "--manifest-path", "fuzz/Cargo.toml", "--example", "proofs")
    if args.check:
        return generator_checks({k: v for k, v in os.environ.items() if not k.startswith("EPHYRA_")})
    if old and args.property and args.property not in BASELINE_FAMILIES:
        p.error("the pre-repair interface has none of the library contracts")
    families = [args.property] if args.property else (BASELINE_FAMILIES if old else FAMILIES)
    batches = [draws(f) for f in families]
    tasks = [item for row in zip(*batches, strict=True) for item in row]
    if args.boundaries:
        tasks += [("edge", str(i), Case(f, *a)) for f in families for i, a in enumerate(BOUNDARIES[f])]
    if not tasks or (args.shrink and (not old or len(tasks) != 1 or tasks[0][0] != "replay")):
        p.error("need cases, --shrink requires one replay with --before")
    os.environ.setdefault("CXX", "g++")
    os.environ.setdefault("CLANGXX", "clang++" if shutil.which("clang++") else "clang++-22")
    cli = Path(os.environ.get("THESEUS", ROOT/".lake/build/bin/theseus"))
    shutil.copy2(cli, work/"theseus")
    os.environ["THESEUS"] = str(work/"theseus")
    versions = {exe: checked(exe, "--version").splitlines()[0] for exe in
                ("lean", "rustc", "cargo", os.environ["CXX"], os.environ["CLANGXX"])}
    revision = checked("git", "rev-parse", "HEAD").strip() if (ROOT/".git").exists() else "archive"
    versions.update(cli=sha256((work/"theseus").read_bytes()).hexdigest(), ephyra="0.0.1",
                    revision=revision,
                    api=sha256((ROOT/"docs/LogicVersion.sha256").read_bytes()).hexdigest())
    if old:
        versions["before_api"] = sha256((old/"docs/LogicVersion.sha256").read_bytes()).hexdigest()
    write(work/"inputs.json", [(kind, point, asdict(c)) for kind, point, c in tasks])
    if "guard" in families:
        screen(proof_guard.family())
        if old:
            proof_guard.prepare(work/"old", old)
        proof_guard.prepare(work/"new", ROOT)
    records = []

    def run(index_task):
        index, (kind, point, case) = index_task
        family = case.family
        cmd = f"python3 fuzz/proof_campaign.py {family}"
        if kind == "edge":
            cmd = f"EPHYRA_TESTS=0 {cmd} --boundaries"
        else:
            cmd = f"EPHYRA_REPLAY={point} EPHYRA_TESTS=0 {cmd}"
        if old:
            cmd += f" --before {quote(str(old))}"
        if args.shrink:
            cmd += " --shrink"
        record = dict(versions=versions, kind=kind, point=point, replay=cmd)
        folder = work / f"{index:03d}-{family}"
        try:
            exercise(folder, old, case, index < len(families), record)
            if args.shrink:
                shrink(work, old, case, record)
        except Exception as error:
            record["error"] = str(error)
            print(folder, error, flush=True)
        return record

    with ThreadPoolExecutor(args.jobs) as pool:
        # Drain other workers before a full MiniVector or FIFO kernel witness.
        # Each such reduction can require several GiB of private memory.
        for serial, batch in groupby(enumerate(tasks), lambda t: t[1][2].family in ("mini", "history", "fifo")):
            records.extend(map(run, batch) if serial else pool.map(run, batch))
    write(work/"results.json", records)
    if any("error" in r for r in records):
        raise SystemExit("Incomplete campaign. Inspect the manifests before reporting.")
    for f in families:
        rows = [r for r in records if r["case"]["family"] == f]
        print(f, len(rows), "cases,", len({r["sha256"] for r in rows}), "sources,",
              len({r["structure"] for r in rows}), "shapes,",
              sum(r.get("before") == "pass" for r in rows) if old else "-", "before,",
              len(rows), "audited,", sum(r["witnesses"] for r in rows), "witnesses,",
              sum(len(r["controls"]) for r in rows), "controls")


if __name__ == "__main__":
    main()
