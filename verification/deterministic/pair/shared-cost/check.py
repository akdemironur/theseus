"""Price the scoped source and inspect the existing shared-record comparisons."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PIN = "2de2fcaa308dcfabc5d5efe562e002de56954384c01a2220067d7a3af3e3abc2"
METER = "scripts/framework_measure.py"
MATRIX = "verification/deterministic/matrix/plan.json"
CASES = dict(loop=["scan", "drain", "partial"], map=["api-a", "api-b"], reuse=["edit-a", "edit-b"])
ARMS = ["specialized", "shared"]
BOTH = [("Direct.B.rejectReplay", "Shared.B.rejectMatches"), ("Direct.rejectMap", "Shared.rejectMap")]


def require(ok, why):
    if not ok:
        raise ValueError(why)


def load():
    raw = (HERE / "inputs.sha256").read_bytes()
    require(sha256(raw).hexdigest() == PIN, "different input inventory")
    modules = {}
    for line in raw.decode().splitlines():
        pin, rel = line.split("  ")
        path = ROOT / rel
        require(path.resolve(strict=True) == path and path.is_relative_to(ROOT) and
                sha256(path.read_bytes()).hexdigest() == pin, "changed input " + rel)
        if path.suffix == ".lean":
            key = "JointModel" if rel == "Theseus/Framework/JointLoop.lean" else path.stem
            require(key not in modules, "ambiguous module")
            modules[key] = path.read_text()
    plan = json.loads((ROOT / MATRIX).read_bytes())
    rows = [r for r in plan["rows"] if r["id"].startswith("record-")]
    require(plan["sharedTrial"] == [r["id"] for r in rows], "different shared trial")
    require([(r["id"],r["applications"],r["arms"]) for r in rows] ==
            [("record-" + k, v, ARMS) for k, v in {**CASES, "change": ["api-b"]}.items()], "panel")
    return modules, json.loads((HERE / "sites.json").read_bytes()), runpy.run_path(str(ROOT / METER))


def spans(spec):
    result = set()
    for elem in spec.split():
        name, interval = elem.split(":")
        lo, hi = map(int, interval.split("-"))
        require(0 < lo <= hi, "invalid span")
        result.update((name, n) for n in range(lo, hi+1))
    return result


def slice_root(lines, name, binders, selection):
    mod, lo, claim, build, end, helpers, support = selection
    def section(a, b):
        return {(mod, i) for i in range(a, b+1)}
    require(0 < lo <= claim <= build < end <= len(lines[mod]), "invalid boundary")
    header = "\n".join(lines[mod][lo-1:claim])
    require(header.startswith("theorem " + name.split(".")[-1] + " ") and
            header.endswith((":=", ":= by")) and
            (end == len(lines[mod]) or not lines[mod][end]), "wrong theorem boundary")
    # Exclude data parameters including type indices. Operations is an
    # externally supplied bundle of behavior laws, counted as one input.
    supplied = re.findall(r"\((ops|link|live|ok|edge|support|range|ordinary|room|ready) :", header)
    require(supplied == binders.split(), "different supplied premise")
    use = section(build+1, end)
    controls = {(m,i) for m,i in use if "fail_if_success" in lines[m][i-1]}
    return dict(statement=section(lo, claim), construction=section(claim+1, build) | spans(helpers),
                use=use-controls, control=controls, imported=spans(support))


def check_pairs(mod, sites):
    compared = re.findall(r"``([\w.]+), ``([\w.]+)\)", mod["SharedAudit"])
    require([(x[1],x[2]) for x in sites["roots"]] + BOTH == compared, "different audit pairs")
    require([x[0] for x in sites["roots"]] == sum(CASES.values(), []) + ["edit-b"], "application order")
    identity = mod["SharedIdentityAudit"]
    for edge in ["Shared.mappedB Shared.B.dispatch", "Shared.mappedB Shared.B.teardown",
                 "Copy.mappedB Copy.dispatch", "Shared.mappedB Copy.dispatch", "Copy.mappedB Shared.B.dispatch"]:
        first, second = edge.split()
        require(identity.count("shared ``" + first + " ``" + second) == 1, "identity edge")
    require(identity.count("#guard_msgs in") == 2 and "compare source copy true" in identity and
            "compare direct projected" in identity and "compare direct ref" in identity and
            "compare ``Pair.Rejection.negativeLookup ``Absence.negativeLookup" in identity,
            "identity controls")
    for control, (reference, projected) in zip(["rejectReplay", "rejectMap"], BOTH, strict=True):
        row = f"(``Specialized.{control},``{reference},``{projected})"
        require(row in identity, "unpaired mutation")


def facts(mod):
    shared = mod["Shared"].splitlines()
    def selection(a, b):
        return "\n".join(shared[a-1:b])
    # Count written projections in the positive roots, omitting their local
    # failure control. The specialized stop readers directly extract the result.
    loop = "\n".join(line for line in mod["SharedLoops"].splitlines()[16:96] if "fail_if_success" not in line)
    uses = {key: len(re.findall(r"\." + key + r"\b", loop))
            for key in ("charge", "ownership", "remaining", "stopped")}
    require(loop.count("Dependencies.advance ") == 3 and loop.count("Dependencies.stop ") == 2 and
            uses == dict(charge=3, ownership=7, remaining=2, stopped=4), "different loop reads")
    direct = "\n".join(line for line in mod["Direct"].splitlines()[17:81] if "fail_if_success" not in line)
    for key in ("charge", "ownership"):
        require(direct.count("." + key + ".") == uses[key], "different specialized effects")
    sites = [i for i,line in enumerate(shared[:159],1) if re.search(r"\bsourceB\.(binding|refresh)\b",line)]
    require(sites == [32,109,121,122,159] and "(reads args).matches" in selection(119,119) and
            "(reads args).matches" in selection(154,154), "detached sourceB")
    # Both shared links rebuild the same field/position proof as Shift,
    # replacing only the source lookup. Count literal rfl terms separately.
    rebuilt = {}
    for role, start, mapped in [("A",33,26),("B",37,32)]:
        old = "".join(mod["Shift"].splitlines()[start-1:start+1])
        new = selection(mapped,mapped+1).replace("source" + role + ".binding", "Binding.fresh _ _")
        require(old.split() == new.split(), "repeated map evidence")
        rebuilt[role] = old.count("rfl")
    require(mod["Direct"].splitlines()[95:104] == shared[71:80], "different local count proof")
    prior = "\n".join(mod["ReuseReset"].splitlines()[92:116])
    rename = {"a":"args", "old":"checked", "args":"gather", "localRoom":"space"}
    require(re.sub(r"\b\w+\b", lambda m: rename.get(m[0],m[0]), prior) == selection(130,153),
            "different local reset proof")
    plans = {}
    for name in ("ReuseCount", "ReuseReset"):
        plan = mod[name].split("def plan : Plan :=",1)[1].split("def world",1)[0]
        plans[name] = re.findall(r"\(\.(call|site|search|layout)\s", plan.replace("atNode", ".site"))
    require(plans == dict(ReuseCount=["site"]*3+["search"]*2,
                          ReuseReset=["call","layout","call","site","site","search"]), "read shape")
    return dict(advance=3, stop=2, effectUses=uses, positiveSourceBReferences=sites,
                repeatedMapReflexivity=rebuilt, repeatedEditProofLines=dict(count=9, reset=24), planLeaves=plans,
                uniquePlanPositions=sum(map(len, plans.values())),
                perRootPlanDemand=len(plans["ReuseCount"])+2*len(plans["ReuseReset"]))


def report(mod, sites, meter):
    lines = {m: v.splitlines() for m,v in mod.items()}
    words = {(m,i): len(meter["WORD"].findall(s)) for m,v in mod.items()
             for i,s in enumerate(meter["strip_comments"](v, ".lean").splitlines(),1)}
    def cost(keys):
        return dict(lines=len(keys), tokens=sum(words[k] for k in keys))
    def charge(entries):
        parts = {k: set.union(*(r[k] for r in entries)) for k in entries[0]}
        all_keys = set.union(*parts.values())
        require(sum(map(len,parts.values())) == len(all_keys), "mixed role")
        direct = all_keys - parts["imported"]
        repeated = {}
        for role in ("construction", "imported"):
            counts = [cost(r[role]) for r in entries]
            repeated[role] = {k:sum(c[k] for c in counts) - n for k,n in cost(parts[role]).items()}
        return dict(**{k: cost(v) for k,v in parts.items()}, local=cost(direct),
                    withSelectedImports=cost(all_keys), repeated=repeated)
    check_pairs(mod,sites)
    groups = {k:{a:[] for a in ARMS} for k in [*CASES,"union"]}
    results = {}
    for case, left, right, binders, direct, common in sites["roots"]:
        group, = [k for k,apps in CASES.items() if case in apps]
        item = dict(application=case, residualInputs=binders.split(), reference=left)
        for arm, name, regions in zip(ARMS,[left,right],[direct,common],strict=True):
            row = slice_root(lines,name,binders,regions)
            if arm == "shared" and case in ("api-b", "edit-b"):
                require(spans("Shared:19-20") <= row["construction"], "missing B read")
                if case == "edit-b":
                    require(spans("Shared:104-110") <= row["construction"], "missing replay evidence")
            groups[group][arm].append(row)
            groups["union"][arm].append(row)
            item[arm] = charge([row])
        results[right] = item
    invalid = {}
    checks = {("leaky","map"): ("rejectMap","rejectMap"), ("leaky","replay"): ("rejectReplay","rejectMatches"),
              ("absence","replay"): ("negativeLookup","negativeLookup")}
    for label, projection, left, right in sites["invalidations"]:
        scope = [spans(x) for x in (left,right)]
        names = checks.pop((label,projection),None)
        require(names, "unexpected or repeated invalidation")
        markers = ["Pair.Rejection.leaky", "change some Stmt.skip"] if label=="leaky" else [
            "change 1 = 0", "beforeJoin"]
        for selection, name in zip(scope, names, strict=True):
            text = "\n".join(lines[m][i-1] for m,i in sorted(selection))
            require("theorem " + name + " " in text and all(marker in text for marker in markers),
                    "different mutation")
        invalid.setdefault(label,{})[projection] = dict(zip(ARMS,map(cost,scope),strict=True))
    require(not checks, "lost invalidation")
    require("body := Stmt.skip" in mod["Rejection"] and "funcs.set 1 noDelete" in mod["Rejection"],
            "different destructor")
    extra = dict(costWithoutSupport="Controls:79-85", crossing="Controls:45-66",
        policySpecialized="ReuseChecks:37-46", policyShared="Shared:84-91",
        hit="Shared:93-98", lostAbsence="Shared:186-197", copy="SharedIdentity:18-56",
        alias="LinkedShift:82-89", lostDelete="LinkedShift:91-96")
    return dict(schema="theseus.shared-source/1", acceptance=False, core=results,
        byProjection={k:{arm:charge(v) for arm,v in group.items()} for k,group in groups.items()},
        facts=facts(mod), invalidations=invalid, separateControls={k:cost(spans(v)) for k,v in extra.items()},
        whole={m:cost({(m,i) for i in range(1,len(v)+1)}) for m,v in lines.items()},
        premiseGroupsPerArm=sum(len(v["residualInputs"]) for v in results.values()),
        moduleObservations=json.loads((HERE/"times.json").read_bytes()),
        checkerCostByRoot=None, dynamicObligations=None)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--against", type=Path)
    cli.add_argument("--evidence", type=Path)
    args = cli.parse_args()
    inputs = load()
    data = report(*inputs)
    if args.evidence:
        observe = runpy.run_path(str(HERE/"times.py"))["observe"]
        require(observe(args.evidence, inputs[0]) == data["moduleObservations"], "receipt mismatch")
    blob = json.dumps(data, indent=2, sort_keys=True) + "\n"
    if args.against:
        require(args.against.read_bytes() == blob.encode(), "retained report changed")
    print(blob, end="")
