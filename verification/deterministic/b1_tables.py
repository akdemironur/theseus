"""The released table products at B1. No launcher and no authority to grant acceptance."""
import ast
from collections import Counter, defaultdict
from contextlib import contextmanager, nullcontext
import json
import math
from pathlib import Path
import re
from statistics import median
from types import SimpleNamespace

import b1_history_eval as proof
import b1_history_recipes as r
import b1_priceview as v
import b1_publicroots as p
from b1_coverage import digest as sha, fields, key, need, read
from b1_current_build import digest, same

ROOT = p.ROOT
SELF = "verification/deterministic/b1_tables.py"
SCHEMA = "theseus.b1-tables/1"
NAME, KEYS = "tables", ["legacy/tables"]
OVERLAY = "scripts/framework_overlay.py"
TEST = "tests/framework_overlay_read.py"
TRIAL_SCRIPT = "scripts/framework_transfer_table.py"
PINS = {
    **p.RECIPES, **v.PIN,
    OVERLAY: "4f71e92b5b4ce4183f0558c6e57c784419df9d147c27e459e4f0d480b0c283c4",
    TEST: "31c402b3816d02bd5aca04ee732a2ff63da01ccbab781ec205f19eda1721bbb0",
    TRIAL_SCRIPT: "2b19ef953254be5a0286664c10dd98d0539ce53ebd981f2a40d129e4f9e140fb",
}
RECORDED = "8772193d19f1f150ca49e62bc7a63001c370762a"
CANONICAL = "509b0b64bfcbb5d89ede1c4fb648d653248736f8"
PRODUCTS = ("comparison.md", "supplement.json", "supplement.md", "transfer.md", "transfer.json")
ARMS = ("legacy", "framework")
PRICES = ["effort", *("measurement-"+a for a in ARMS)]
CAMPAIGNS = ["frozen", "fresh"]
LAST = "extension-workers"
CONTROL = "Two serial arms, 750 stages and eight annotated ranges checked\n"

# Keep published row order. The table orders trials by round, unlike the stage chronology.
TRIALS = (
    ("v1-transfer", "first", 1, "original", "first"),
    ("v2-recheck", "recheck", 1, "original", "recheck"),
    ("v2-assisted", "assisted", 1, "assisted", "assisted"),
    ("v3-round1-recheck", "recheck", 1, "original", "recheck"),
    ("v3-round1-assisted", "recheck", 1, "assisted", "recheck"),
    ("v2-transfer", "first", 2, "original", "first"),
    ("v3-round2-recheck", "recheck", 2, "original", "recheck"),
    ("v3-round2-assisted", "assisted", 2, "assisted", "assisted"),
    ("v3-transfer", "first", 3, "original", "first"),
)
ROLES = ("contract", "body", "helper", "client", "link", "safety", "witness", "control")

HISTORY = [t[0] for t in TRIALS]
NEEDED = HISTORY + PRICES + CAMPAIGNS + [LAST]


def paths(root):
    return [r.out(root, n)/("cost" if n=="effort" else "runs") for n in PRICES]


def recipe(root):
    cost, left, right = paths(root)
    archive = root/"legacy-inputs/launch"
    args = [cost, left, right]
    py = p.PY
    steps = [
        ["git", "diff", "--check", CANONICAL, "HEAD"],
        ["git", "status", "--porcelain", "--ignored"],
        [*py, TEST],
        [*py, TEST, "--evidence", *args, archive],
        [*py, OVERLAY, *args, "--launch", archive],
    ]
    env = p.steps(root,"ordinary")[0]["env"]
    out = r.out(root,NAME)
    return [dict(argv=list(map(str,a)), cwd=str(ROOT), log=f"{i:03}.log",
                 env=dict(env,TMPDIR=str(out/"tmp"),EPHYRA_REGRESSIONS_DIR=str(out/f"regressions-{i}")))
            for i,a in enumerate(steps)]


def sources(root, src):
    need(Path(__file__).resolve()==ROOT/SELF and Path.cwd()==ROOT and root.is_absolute()
         and root.resolve()==root and not root.is_relative_to(ROOT)
         and not set(":\r\n\\").intersection(str(root)), "tables roots")
    for m in (v,v.panel,p,p.b,proof,r,r.launch):
        need(Path(m.__file__).resolve()==ROOT/m.SELF, "reader identity")
    for path in [SELF, v.SELF,v.panel.SELF,p.SELF,p.b.SELF,proof.SELF,r.SELF,r.launch.SELF,
                 *(p.c.BASE+"b1_"+n+".py" for n in ("legacyprice","extensions","morelegacy","history_inner")),
                 *PINS]:
        actual = digest(ROOT/path)
        same(src["files"][path]["sha256"],actual,path)
        if path in PINS:
            same(actual,PINS[path],"recipe "+path)
    same(p.c.policies()[0]["canonical"],RECORDED,"launch commit")


def reservation(src):
    spec = dict(policy=key([p.c.policies()[0]["plan_sha256"],NAME]),lane="serial",revision=src["commit"])
    return dict(keys=KEYS,revision=src["commit"],lane="serial",condition=None,policy=key([spec]))


def bind(root,src):
    first = recipe(root)[0]
    return dict(**reservation(src),output=r.out(root,NAME).name,argv=first["argv"],env=first["env"])


def jobs(root,src,reserved):
    sources(root,src)
    same(reserved[KEYS[0]],reservation(src),"tables slot")
    return [bind(root,src)]


def anchor(work, item, expected, until):
    """Item is an authenticated verdict provided by the supervisor, never chosen from stage files."""
    same({k:item[k] for k in expected},expected,"stage scope")
    need(type(item["startNs"]) is type(item["endNs"]) is int and
         0<item["startNs"]<item["endNs"]<=until,"stage order")
    path = work/"receipt.json"
    body = read(path,item["observation"])
    need(path.stat().st_nlink==1,"linked observation")
    extra = dict(observation=item["observation"],status="checked-observations",acceptance=False)
    if item["stage"] in HISTORY+[LAST]:
        extra["newBodyCredits"] = 0
    same(item,dict(**body,**extra),"stage verdict")
    return item["observation"]


def require_inputs(root,src,job,review,context,lo):
    # Import these priced/generated stage inventories only for the post-barrier runtime reader.
    import b1_extensions as ext
    import b1_morelegacy as gen
    import b1_legacyprice as price
    sources(root,src)
    same(job,bind(root,src),"tables route")
    fields(context,"build launch previous")
    build,launch,items = (context[k] for k in ("build","launch","previous"))
    same(sorted(items),sorted(NEEDED),"table prerequisites")
    price.prerequisite(root,src,review,lo,"measurement-legacy",build,launch)
    stop = items[LAST]["startNs"]
    observed = {}
    for name in NEEDED:
        work, item = r.out(root,name),items[name]
        expected = dict(stage=name,revision=src["commit"],tree=src["tree"],review=review,exit=0)
        if name in HISTORY:
            expected.update(schema="theseus.b1-history-inner/1",key="legacy/"+name)
            owner = r.bind(root,src,name)
        else:
            expected.update(build=build["observation"])
            if name in PRICES:
                expected.update(schema=price.SCHEMA,canonical=launch["observation"])
                owner = price.bind(root,src,name)
            elif name in CAMPAIGNS:
                expected.update(schema=gen.SCHEMA)
                owner = gen.bind(root,src,name)
            else:
                expected.update(schema=ext.SCHEMA)
                owner = ext.bind(root,src,"workers")
        expected.update(command=key(owner))
        observed[name] = anchor(work,item,expected,lo if name==LAST else stop)
        if name in HISTORY:
            inventory = proof.tree(work,True)
        elif name in PRICES:
            inventory = price.inventory(work,name,price.recipe(root,name))
        elif name in CAMPAIGNS:
            inventory = gen.inventory(work,name)
        else:
            inventory = ext.inventory(work,"workers",len(item["costs"]["intervals"]))
        same(key(inventory),item["artifacts"],"linked artifact "+name)
    return dict(build=build["observation"],canonical=launch["observation"],previous=observed)


def dispatch(root,src,job,review,context,lo):
    require_inputs(root,src,job,review,context,lo)
    return recipe(root)


def paired(arms):
    same(sorted(arms),sorted(ARMS),"arm names")
    orders = []
    for arm in ARMS:
        rows = arms[arm]["rows"]
        need(len(rows)==54,"all fresh and repeat attempts")
        order = []
        for i,row in enumerate(rows):
            need(type(row["wall_s"]) in (int,float) and 0<row["wall_s"]<math.inf
                 and type(row["automatic"]) is bool and row["eligible"] is True
                 and type(row["class"]) is str and row["class"],"measurement scope")
            same([row["pass"],row["outcome"],row["failure"],row["attempt"]],
                 [("fresh","repeat")[i%2],"complete proof",None,0],"successful matched attempt")
            order.append([row[k] for k in ("id","target","sources","shape","eligible")])
        same(order[::2],order[1::2],"repeat order")
        need(len({(x[0],x[1]) for x in order})==27 and len({x[0] for x in order})==21,"target denominator")
        orders.append(order)
    same(*orders,"matched arms")


def comparison(arms,metrics,samples):
    paired(arms)
    arms = [arms[a] for a in ARMS]
    lines = ["# Matched judgments", "",
             "Times sum all target rows in a task. Repeats use the same sources and warm dependencies.",
             "Automatic credit requires success on every target of the task.", "",
             "| Task | Targets | Automatic | Classes | Launch s | Repeat s | Current s | Repeat s |",
             "|---|---:|---|---|---:|---:|---:|---:|"]
    keys = ("id", "target", "pass", "sources", "shape", "eligible")
    for left, right in zip(arms[0]["rows"], arms[1]["rows"], strict=True):
        need(all(left[k] == right[k] for k in keys), f"arms differ at {left['target']}")
    tasks = sorted({row["id"] for row in arms[0]["rows"]})
    for task in tasks:
        current = [r for r in arms[1]["rows"] if r["id"] == task and r["pass"] == "fresh"]
        times = [sum(r["wall_s"] for r in arm["rows"] if r["id"] == task and r["pass"] == p)
                 for arm in arms for p in ("fresh", "repeat")]
        classes = ", ".join(sorted({r["class"] for r in current}))
        credit = "yes" if all(r["automatic"] for r in current) else "no"
        lines.append(f"| {task} | {len(current)} | {credit} | {classes} | "
                     + " | ".join(f"{t:.3f}" for t in times) + " |")
    for view, label in (("spans", "By declaration range"), ("replacement", "By full module")):
        table = metrics[view]["matched"]
        need(sorted(table["tasks"]) == tasks, "inconsistent cost denominator")
        lines += ["", "## " + label, "", "| Scope | Family | Mechanical tokens | Reduction | "
                  "All authored tokens | Reduction |", "|---|---|---:|---:|---:|---:|"]
        for kind, summary in sorted(table["family"].items()):
            for family, row in sorted(summary["rows"].items()):
                cells = [kind, family]
                for category in ("mechanical", "authored"):
                    x = row[category]
                    reduction = "n/a" if x["reduction"] is None else f"{x['reduction']:.1%}"
                    cells += [f"{x['before']} → {x['after']}", reduction]
                lines.append("| " + " | ".join(cells) + " |")
            med = summary["median"]
            lines.append(f"| {kind} | Median | | {med['mechanical']:.1%} | | {med['authored']:.1%} |")
    lines += ["", "## Generated inputs", "",
              "| Sample | Rows | Sources | Shapes | Automatic clients | Assisted clients | Native runs |",
              "|---|---:|---:|---:|---:|---:|---:|"]
    for phase in ("frozen", "fresh"):
        r = samples[phase]
        lines.append(f"| {phase} | {r['planned']} | {r['sources']} | {r['shapes']} | "
                     f"{r['totals']['automatic_clients']} | {r['assisted_clients']} | {r['totals']['native']} |")
    text = "\n".join(lines) + "\n"
    return text, len(tasks)


def billed(archive,entry,attempt,cid,module,meter):
    origin, source = entry["input"].split("/",1)
    need(origin in ("sources","proofs") and source==f"{cid}/{module}.lean"
         and re.fullmatch("[a-zA-Z0-9_-]+",cid) and re.fullmatch(r"\w+",module),"source identity")
    file = archive/origin/source
    raw = file.read_bytes()
    need(digest(file)==sha(raw),"direct proof input")
    content = raw.decode("utf8").replace("\r\n","\n").replace("\r","\n")
    row = dict(sha256=sha(raw),lines=len(content.splitlines()),
               tokens=len(meter.WORD.findall(meter.strip_comments(content,".lean"))))
    same(row,attempt[origin][source],"source cost")
    return row


def totals(records):
    def total(items):
        return dict(files=len(items),lines=sum(a["lines"] for a in items),tokens=sum(a["tokens"] for a in items))
    return dict(expanded=total(records),distinct=total({a["sha256"]:a for a in records}.values()))


def trial(folder,version,plan,mode,meter):
    data = proof.read(folder/"inputs.json")
    summary = proof.read(folder/"summary.json")
    archive = folder/"archive"
    attempt = data["attempt"]
    same(proof.read(archive/"attempt.json"),attempt,"trial plan")
    rows,groups = summary["records"],attempt["groups"]
    same([summary["round"],summary["mode"],data["pass"],summary["planned"],len(groups)],
         [f"v{version}-initial",mode,mode,39,39],"trial identity")
    by_case = defaultdict(dict)
    for row in rows:
        cid,mod,t = row["case"],row["module"],row["wall_s"]
        need(mod not in by_case[cid] and type(t) in (float,int) and 0<=t<math.inf,"group and elapsed")
        need(row["peak_kib"] is None or type(row["peak_kib"]) is int and row["peak_kib"]>=0,"peak")
        by_case[cid][mod] = row
    same(sorted(by_case),sorted(groups),"case set")
    bills,elapsed = {role:[] for role in ROLES}, []
    opened = complete = 0
    for cid,group in groups.items():
        units = by_case[cid]
        same(sorted(units),sorted(group),"module set")
        caller, = (u for u in units.values() if u["role"]=="client")
        opened += caller["status"]=="pass"
        success = all(u["status"]==("matched control" if u["role"]=="control" else "pass") for u in units.values())
        complete += success
        elapsed.append((sum(u["wall_s"] for u in units.values()),cid))
        for mod,entry in group.items():
            u,role = units[mod],entry["role"]
            same([u["role"],u["complete_case"],u["automatic"]],
                 [role,success,success and mode=="first" and role=="client"],"per-role eligibility")
            if role in ("header","program"):
                same(entry["input"],None,"generated input")
            else:
                need(role in bills,"unpriced role")
                bills[role].append(billed(archive,entry,attempt,cid,mod,meter))
    outcomes = dict(Counter(u["status"] for u in rows))
    seconds = sum(u["wall_s"] for u in rows)
    auto = complete if mode=="first" else 0
    same([summary[k] for k in ("groups","outcomes","wall_s","complete","automatic_clients","automatic_bodies")],
         [len(rows),outcomes,seconds,complete,auto,0],"trial totals")
    worst,slow = max(elapsed)
    return dict(version=version,plan=plan,mode=mode,groups=len(rows),seconds=seconds,open=opened,
                automatic=auto,complete=complete,controls=outcomes.get("matched control",0),
                blocked=outcomes.get("blocked",0),median=median(t for t,_ in elapsed),maximum=worst,
                slow=slow,peak_kib=max(u["peak_kib"] or 0 for u in rows),
                billing={role:totals(items) for role,items in bills.items()})


def transfers(root,meter):
    data = {n:trial(r.out(root,n)/folder,version,plan,mode,meter)
            for n,folder,version,plan,mode in TRIALS}
    lines = ["# Transfer measurements", "",
             "Each row retains all 39 cases. An open caller can pass before its provider.",
             "Only fully checked first attempts earn automatic client credit. No body earns automatic credit.", "",
             "| Stage | Selection | Plan | Mode | Groups | Blocked | Controls matched | Open | Complete | Automatic |",
             "|---|---:|---|---|---:|---:|---:|---:|---:|---:|"]
    for stage, r in data.items():
        lines.append(f"| {stage} | {r['version']} | {r['plan']} | {r['mode']} | {r['groups']} | "
                     f"{r['blocked']} | {r['controls']} | {r['open']} | {r['complete']} | {r['automatic']} |")
    lines += ["", "## Proof-stage time and peak memory", "",
              "Sum measured group seconds per case, including commands that failed.",
              "Blocked groups add no time. Trials with different completed work are not paired speed tests.",
              "Native observations are measured separately.", "",
              "| Stage | Total s | Median s | Max s | Slowest case | Peak KiB |",
              "|---|---:|---:|---:|---|---:|"]
    for stage, r in data.items():
        lines.append(f"| {stage} | {r['seconds']:.2f} | {r['median']:.2f} | {r['maximum']:.2f} | "
                     f"{r['slow']} | {r['peak_kib']} |")
    lines += ["", "## Lean input tokens", "",
              "Each cell gives expanded / byte-distinct tokens within the role, including blocked files.",
              "Model files, interactive proofs and generated modules use the same lexical counter.",
              "The separate trial ledgers charge the emitters. Totals here exclude translated C++.", "",
              "| Stage | " + " | ".join(ROLES) + " |", "|---|" + "---:|" * len(ROLES)]
    for stage, r in data.items():
        cells = [f"{b['expanded']['tokens']} / {b['distinct']['tokens']}" for b in r["billing"].values()]
        lines.append("| " + stage + " | " + " | ".join(cells) + " |")
    return data, "\n".join(lines) + "\n"


def overlay(env):
    """Pinned calculation functions only. No imports, CLI, writes, or older plan execution."""
    raw = (ROOT/OVERLAY).read_bytes()
    same(sha(raw),PINS[OVERLAY],"supplement source")
    m = v.meter(env)
    cost = v.local(v.COST,meter=m,launch=v.local(v.SCOPE))
    stress = v.local(v.STRESS,M=m,ROOT=ROOT,digest=m.digest,check=m.check,
                     check_axioms=v.local(v.AXIOMS).check_axioms)
    ns = dict(defaultdict=defaultdict,Path=Path,contextmanager=contextmanager,chdir=nullcontext,
              math=math,json=json,M=m,C=cost,check=m.check,digest=m.digest,read=v.read,
              profile_units=stress.profile_units)
    tree = ast.parse(raw)
    names = "graph_at guidance meter_source sources stage stage_name timings report markdown".split()
    tree.body = [node for node in tree.body if isinstance(node,(ast.Assign,ast.FunctionDef))]
    same([n.name for n in tree.body if isinstance(n,ast.FunctionDef)],names,"supplement import boundary")
    exec(compile(tree,OVERLAY,"exec"),ns)
    return SimpleNamespace(**ns)


def pretty(obj):
    return json.dumps(obj,sort_keys=True,indent=2,allow_nan=False)+"\n"


def supplement(root,env,metrics):
    reader = overlay(env)
    expected = reader.report(*paths(root),root/"legacy-inputs/launch")
    guide = expected["guidance"]
    same([expected["schema"],sorted(expected["timing"]),len(guide["rows"]),guide["plan_hints"],
          guide["selected_union"],guide["invariant_union"],metrics["spans"]["after"]["combined"]["invariant"]],
         [1,sorted(ARMS),8,dict(lines=18,tokens=258),dict(lines=62,tokens=862),
          dict(lines=157,tokens=2843),dict(lines=157,tokens=2843)],"annotation costs")
    for arm,n in zip(ARMS,(372,378),strict=True):
        timing = expected["timing"][arm]
        same([timing["stages"],len(timing["rows"]),sum(len(r["stages"]) for r in timing["rows"])],
             [n,54,n],"charged stages")
    return dict(**expected,markdown=reader.markdown(expected)),reader.M


def messages(logs,expected):
    quiet,status,tests,controls,report = logs
    # Retain ignored build products but reject tracked dirt and unreviewed source additions.
    need(quiet=="" and all(line.startswith("!! ") for line in status.splitlines()),"release checkout")
    need(re.fullmatch(r"\.\.\n-{70}\nRan 2 tests in \d+\.\d+s\n\nOK\n",tests),"reader self-tests")
    same(controls,CONTROL,"reader controls")
    same(report,pretty(expected),"supplement bytes")


def products(root,env,logs):
    cost,left,right = paths(root)
    arms = dict(zip(ARMS,(proof.read(d/"summary.json") for d in (left,right)),strict=True))
    samples = {n:proof.read(r.out(root,n)/"campaign/report.json") for n in CAMPAIGNS}
    metrics = proof.read(cost/"effort.json")
    table,tasks = comparison(arms,metrics,samples)
    detail,meter = supplement(root,env,metrics)
    messages(logs,detail)
    data,transfer = transfers(root,meter)
    results = (table,logs[4],detail["markdown"],transfer,pretty(data))
    files = {name:text.encode() for name,text in zip(PRODUCTS,results,strict=True)}
    summary = dict(tasks=tasks,table_sha256=sha(files["comparison.md"]),
                   supplement_sha256=sha(files["supplement.json"]),transfer_sha256=sha(files["transfer.md"]),
                   trials=len(data))
    return files, summary


def inventory(out,steps,products):
    tree = proof.tree(out,True)
    dirs = ["tmp",*(f"regressions-{i}" for i in range(len(steps)))]
    same(tree["dirs"],sorted(dirs),"output directories")
    same(sorted(tree["files"]),sorted(["commands.json",*products,*(s["log"] for s in steps)]),"tables files")
    return tree


def inspect(root,src,job,review,context,lo,hi,written):
    links = require_inputs(root,src,job,review,context,lo)
    out,steps = r.out(root,NAME),recipe(root)
    state = inventory(out,steps,PRODUCTS if written else ())
    hashes = state["files"]
    rows = read(out/"commands.json",hashes["commands.json"])
    charges = p.commands(steps,rows,hashes,lo,hi)
    need(all(row["peakKiB"]>0 for row in rows),"missing RSS")
    logs = p.read_logs(out,steps,hashes)
    files,result = products(root,steps[0]["env"],logs)
    expected = {k:sha(v) for k,v in files.items()}
    if written:
        same({k:hashes[k] for k in files},expected,"rendered tables")
    same(proof.tree(out,True),state,"stage drift")
    same(require_inputs(root,src,job,review,context,lo),links,"input drift")
    verified = dict(state,files={**hashes,**expected})
    receipt = dict(schema=SCHEMA,key=KEYS[0],stage=NAME,revision=src["commit"],tree=src["tree"],
                   review=review,command=key(job),commands=hashes["commands.json"],**links,
                   startNs=lo,endNs=hi,exit=0,costs=charges,artifacts=key(verified),
                   files=expected,result=result)
    return files,receipt


def render(root,src,job,review,context,lo,hi):
    """After five child logs, before products. Return bytes only. hi may be a provisional cutoff."""
    return inspect(root,src,job,review,context,lo,hi,False)[0]


def supervisor(root,src,job,review,context,lo,hi):
    return inspect(root,src,job,review,context,lo,hi,True)[1]


def check(root,src,job,review,before,context):
    out = r.out(root,NAME)
    path = out/"receipt.json"
    lo,hi = before["startNs"],before["endNs"]
    same(before,dict(command=key(job),startNs=lo,endNs=hi,exit=0,sha256=digest(path)),"supervisor stamp")
    receipt = read(path,before["sha256"])
    same(receipt,supervisor(root,src,job,review,context,lo,hi),"reconstructed tables")
    need(path.stat().st_nlink==1 and digest(path)==before["sha256"],"receipt drift")
    return dict(**receipt,observation=before["sha256"],status="checked-observations",
                acceptance=False,newBodyCredits=0)
