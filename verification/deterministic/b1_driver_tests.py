"""First-wave public driver unit tests. Build descriptors and recheck observed logs, never execute them."""
import ast
from pathlib import Path
import re
import sys

from b1_barrier import capture, integer, same, sha
import b1_coverage as c
from b1_coverage import key, need
import b1_current_build as build

ROOT = c.HERE.parents[1]
BASE = c.BASE
SELF = BASE+"b1_driver_tests.py"
OWNER = "driver-tests"
SCHEMA = "theseus.b1-driver-tests/1"

# Per-suite minima at review. More methods and new test_b1_*.py are automatically mandatory.
# The independent snapshot pins every byte and the reader derives exact method IDs for the revision.
FLOOR = """
active:7 adapter:7 apps:11 barrier:10 barrier_review:1 certificate:5 changes:12
checkpoint:9 cleanup:5 complete:25 components:11 composition_law:7 consumers:10 controls:9 count:4 countmap:4
coverage:11 current:4 current_build:9 diagnose:7 direct:9 edit:25 edit_arm:16 edit_baseline:19
edit_consumption:7 edit_join:22 edit_review:7 edit_support:19 edit_trace:7 editor:5 enclosing:7
extensions:16 extract:4 for:5 history:7 history_inner:12 icontrol:9 idle:5
infer:9 invalidations:7 invoke:14 isupport:6 join:9 launch:8 legacyprice:11
lemma:6 lifetime:6 linked_infer:13 links:11 loopcuts:6 match:9 mixed:7
mode_invocation:4 mode_protocol:4 mode_reconstruction:7 mode_spatial:7 mode_specification:6 modes:17 morelegacy:9 overlap:12 outcomes:14
packages:14 panel:8 plain:17 prep:8 projected_laws:5 projection:4 projection_roles:9 public:13
publicroots:10 pure:5 record_change:4 records:7 registry:11 reset:5 resolver:15
resolver_public:1 score:21 sdk:6 seals:9 separation:7 shadow:10 snapshot:8
specialize:5 specification:27 stress:17 substitution:15 suite_mounts:4 traces:7 transport:6
traversal:11 value_rows:5 versions:5 views:6 wide:4 workflow:17 plain_lake:7 driver_tests:8 tables:5
"""
REQUIRED = {BASE+("test_" if tag=="plain_lake" else "test_b1_")+tag+".py":int(limit)
            for item in FLOOR.split() for tag,limit in [item.split(":")]}

# These are driver-level mutations. Keep real historical and occurrence obligations separate.
REFERENCES = {
    "report:partial-plan": ("coverage","Coverage.test_corruption"),
    "report:double-credit": ("barrier","Barrier.test_costs_and_visibility"),
    "report:invalidated-input": ("snapshot","Roster.test_index_modes_and_bytes"),
    "replay:omitted-object": ("current_build","Build.test_modules"),
    "replay:extra-object": ("current_build","Build.test_modules"),
    "replay:skipped-payload": ("shadow","Trial.test_mutations"),
}


def members(path, raw):
    """Supported subset of unittest discovery. No import, evaluation or execution of a test file."""
    tree = ast.parse(raw,filename=path)
    need(tree.body and isinstance(tree.body[-1], ast.If) and
         ast.unparse(tree.body[-1].test)=="__name__ == '__main__'", "missing main guard "+path)
    main = tree.body[-1]
    prelude = [ast.unparse(n) for n in main.body[:-1]]
    need(not main.orelse and prelude in ([], ["sys.addaudithook(disallow_process)"]) and ast.unparse(main.body[-1]) in
         ("unittest.main()", "unittest.main(verbosity=2)"), "nonstandard launcher "+path)
    cases = {}
    mock = any(isinstance(n,ast.ImportFrom) and n.module=="unittest.mock" and
               any(alias.name=="patch" and not alias.asname for alias in n.names) for n in tree.body)
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            need(node.name!="load_tests" and not node.name.startswith("test"), "custom discovery "+path)
        if not isinstance(node,ast.ClassDef):
            continue
        bases = [ast.unparse(b) for b in node.bases]
        methods = [m for m in node.body if isinstance(m,(ast.FunctionDef,ast.AsyncFunctionDef))
                   and m.name.startswith("test")]
        live = len(bases)==1 and (bases[0]=="unittest.TestCase" or bases[0] in cases)
        need(live or not methods, "unreviewed tests "+path)
        if not live:
            continue
        need(not node.decorator_list and node.name not in cases and not cases.get(bases[0]),
             "decorated, duplicate or inherited test collection "+path)
        own = cases[node.name] = {}
        for m in methods:
            ordinary = all(mock and isinstance(dec,ast.Call) and ast.unparse(dec.func)=="patch.object"
                           for dec in m.decorator_list)
            need(isinstance(m,ast.FunctionDef) and ordinary and m.name not in own,
                 "custom, asynchronous or duplicate method "+path)
            doc = ast.get_docstring(m,clean=False)
            own[m.name] = doc.strip().split("\n")[0].strip() if doc and doc.strip() else None
    rows = [[name+"."+method, cases[name][method]] for name in sorted(cases) for method in sorted(cases[name])]
    need(rows, "empty driver test "+path)
    return rows


def suite_names(paths):
    result = set()
    for name in paths:
        if not name.startswith(BASE+"test") or "/" in name[len(BASE):] or not name.endswith(".py"):
            continue
        if name == BASE+"test_baseline.py":
            continue  # historical protocol, outside the B1 controller
        need(re.fullmatch(r"test_(?:b1_[a-z0-9_]+|plain_lake)\.py", name[len(BASE):]), "unclassified test "+name)
        result.add(name)
    return result


def catalog(files, physical, read, minimum=REQUIRED, links=REFERENCES):
    """Reconcile reviewed paths, actual directory membership, source bytes and method inventory."""
    disk = suite_names(physical)
    need(disk and set(minimum)<=disk, "deleted mandatory suite")
    tests = {}
    for path in sorted(disk):
        verified = files[path]["sha256"]
        raw = read(path)
        same(c.digest(raw), verified, "driver suite "+path)
        methods = members(path, raw)
        need(len(methods)>=minimum.get(path,1), "short suite "+path)
        tests[path] = dict(sha256=verified, methods=methods)
    same(sorted(disk), sorted(suite_names(files)), "test files in authenticated source")
    for control, (suite,method) in links.items():
        need(method in {m for m,_ in tests[BASE+"test_b1_"+suite+".py"]["methods"]},
             "missing driver control "+control)
    return tests


def read_file(path):
    need(path.resolve(strict=True)==path and path.is_file() and path.stat().st_nlink==1,
         "indirect input "+str(path))
    return path.read_bytes()


def inventory(src):
    need(Path.cwd()==ROOT and Path(__file__).resolve()==ROOT/SELF, "installed driver test adapter")
    for path in (SELF, BASE+"b1_barrier.py", BASE+"b1_coverage.py", BASE+"b1_order.py", build.SELF,
                 BASE+"b1_resolver.py", BASE+"b1_snapshot.py"):
        same(c.digest(read_file(ROOT/path)), src["files"][path]["sha256"], path)
    _, matrix, _ = c.policies()
    acceptance, = [r for r in matrix["rows"] if r["id"]=="acceptance"]
    same(acceptance["controls"],list(REFERENCES),"acceptance control vocabulary")
    need("driver-tests" in acceptance["charge"],"driver charge")
    physical = [BASE+p.name for p in c.HERE.iterdir()]
    return catalog(src["files"], physical, lambda name: read_file(ROOT/name))


def bind(src):
    revision = src["commit"]
    spec = dict(policy=key(revision),lane="serial",revision=revision)
    return dict(keys=[OWNER],policy=key([spec]),condition=None,lane="serial",revision=revision)


def recipe(root, tests, exe, base):
    stages = []
    for i,(suite,row) in enumerate(tests.items()):
        path = root/OWNER
        stages.append(dict(suite=suite,sha256=row["sha256"],methods=key(row["methods"]),
                           argv=[exe,"-IB","-W","error",suite,"-v"],cwd=str(ROOT),
                           env=dict(base,TMPDIR=str(path/f"tmp-{i:03}"),
                                    EPHYRA_REGRESSIONS_DIR=str(path/f"regressions-{i:03}")),
                           stdout=f"{i:03}.stdout",stderr=f"{i:03}.stderr"))
    return stages


def prepared(root, src):
    need(root.is_absolute() and root.resolve(strict=True)==root and root.is_dir() and
         not root.is_relative_to(ROOT) and not set(":\n\r").intersection(str(root)), "external driver output")
    tests = inventory(src)
    python = Path(sys.executable).resolve(strict=True)
    stages = recipe(root,tests,str(python),build.environment())
    anchor = stages[0]
    job = dict(bind(src),argv=anchor["argv"],env=anchor["env"],output=OWNER)
    return job, stages, tests, build.digest(python)


def jobs(root, src, reserved):
    job, _, _, _ = prepared(root,src)
    same(reserved[OWNER],bind(src),"first reservation")
    return [job]


def dispatch(root, src, job):
    expected, steps, tests, python = prepared(root, src)
    same(job,expected,"driver anchor")
    return steps, dict(suites=tests,python=python)


def report(raw, methods):
    """CPython's direct-script verbose unittest protocol, separate stderr, no color."""
    lines = raw.decode("utf8").split("\n")
    identifiers = []
    pos = 0
    for identifier,doc in methods:
        method = identifier.split(".")[-1]
        name = f"{method} (__main__.{identifier})"
        expected = ([name,doc+" ... ok"] if doc else [name+" ... ok"])
        same(lines[pos:pos+len(expected)], expected, "driver test "+identifier)
        pos += len(expected)
        identifiers.append(identifier)
    same(lines[pos:pos+2],["","-"*70],"suite separator")
    pos += 1
    n = len(identifiers)
    expected = f"Ran {n} test"+("s" if n!=1 else "")+" in "
    need(len(lines)==pos+5 and re.fullmatch(re.escape(expected)+r"\d+\.\d{3}s",lines[pos+1]),
         "unittest total or timing")
    same(lines[pos+2:],["","OK",""],"suite terminal result")
    return identifiers


def header(src, job, review, manifest):
    return dict(schema=SCHEMA,revision=src["commit"],tree=src["tree"],review=sha(review),
                command=key(job),python=sha(manifest["python"]),inventory=key(manifest["suites"]))


def archive(folder, expected, steps, tests, stamp):
    """Read sealed observations only. Chosen commands, suite paths and methods come from public source."""
    need(folder.resolve(strict=True)==folder, "indirect output tree")
    c.fields(stamp,"command startNs endNs exit sha256")
    same([sha(stamp["command"]),stamp["exit"]],[expected["command"],0],"supervisor binding")
    lo,hi = integer(stamp["startNs"],1), integer(stamp["endNs"],1)
    receipt = capture(folder/"receipt.json",stamp["sha256"])
    same(c.digest(c.encode(receipt)+b"\n"),stamp["sha256"],"canonical receipt")
    rows = receipt["events"]
    same(receipt, dict(expected,events=rows), "driver test identity")
    need(len(rows)==len(steps)==len(tests)>0, "missing or extra driver tests")
    want, used, summary, tail = {"receipt.json"}, set(), [], lo
    for i,(cmd, row, suite) in enumerate(zip(steps, rows, tests, strict=True)):
        same(cmd["suite"],suite,"test order")
        for prefix in ("tmp","regressions"):
            label=f"{prefix}-{i:03}"
            want.add(label)
            d=folder/label
            need(d.resolve(strict=True)==d and d.is_dir() and not list(d.iterdir()), "residual scratch "+label)
        raw = {}
        for stream in ("stdout","stderr"):
            rel=cmd[stream]
            want.add(rel)
            raw[stream]=read_file(folder/rel)
        usage = {k:integer(row[k],int(k in ("startNs","endNs","peakKiB"))) for k in
                 ("startNs","endNs","userUs","systemUs","peakKiB")}
        need(tail <= usage["startNs"] < usage["endNs"] <= hi,"serial test interval")
        tail=usage["endNs"]
        record = dict(**cmd,**usage,exit=0,stdoutSha256=c.digest(raw["stdout"]),stderrSha256=c.digest(raw["stderr"]))
        same(row,record,"driver command and result")
        ids=report(raw["stderr"],tests[suite]["methods"])
        for name in ids:
            need((suite,name) not in used,"duplicate test")
            used.add((suite,name))
        summary.append(dict(suite=suite,ids=ids,receipt=key(row)))
    same(sorted(p.name for p in folder.iterdir()),sorted(want),"driver test inventory")
    costs = {k:sum(r[k] for r in rows) for k in ("userUs","systemUs")}
    children=sum(r["endNs"]-r["startNs"] for r in rows)
    costs.update(elapsedNs=hi-lo,childrenNs=children,otherNs=hi-lo-children,
                 peakChildKiB=max(r["peakKiB"] for r in rows))
    return dict(**expected,status="checked-observations",observation=stamp["sha256"],suiteCount=len(rows),
                methodCount=len(used),summaries=summary,costs=costs,acceptance=False,newBodyCredits=0)


def check(root, src, job, review, before):
    steps, manifest = dispatch(root,src,job)
    result = archive(root/OWNER,header(src,job,review,manifest),steps,manifest["suites"],before)
    same(dispatch(root,src,job), (steps,manifest),"inventory after test")
    return result
