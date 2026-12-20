"""Post-score closure of arbitrary client histories and direct caller law-use audits."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path

import framework_accept_history as H
from framework_accept_history import E, digest, read, same, check as require

AUTO = "Theseus.Framework.Automatic."
CLASS = AUTO + "Class."
METHODS = {
    "v1": dict(record=("offer", "prior", "finish"), lag=("sample", "ready", "choose"),
               ticket=("exchange", "vacant", "choose")),
    "v2": dict(array=("submit", "current", "finish"), dynamic=("record", "waiting", "choose"),
               lifetime=("submit", "unfunded", "choose")),
    "v3": dict(array=("feed", "total", "finish"), dynamic=("mark", "covered", "choose"),
               lifetime=("request", "active", "choose")),
}
PAIRS = {"v1": ("lag", "ticket"), "v2": ("array", "lifetime"), "v3": ("array", "lifetime")}
FIRST_PLAN = dict(proofs="8bb3c45902753c159a02a7696d39c30bc30e74bb175c7d8d4e63c7522c046c7c",
                  sources="d6cebd439b9cb5b11b146daabc643d0c14f98426cf13c8e591961731c6ee5752",
                  groups="89123dafdee773afe569aac66850870f47ccedd5427cad322cff3c3db8a07cb3")
THIRD_INITIAL = "621375dcd7d5de996e943c38b69b77872ca928ed9e3d12373287bc012fa34eed"

# Each selector is applied to the actual lambda-bound proof argument.
# No counting the binder's type or a class name elsewhere in the closure.
PROJECTIONS = """
open Meta Theseus.Framework.Automatic
namespace Transfer

run_meta do
  let some (.thmInfo info) := (← getEnv).checked.get.find? ``Transfer.caller
    | throwError "missing caller"
  lambdaTelescope info.value fun xs body => do
    for x in xs do
      let ty ← inferType x
      let some head := ty.getAppFn.constName? | continue
      let (key, projection) ←
        if head == ``Class.DefaultCtor then
          pure ((← inferType ty.appArg!).appArg!, ``Class.DefaultCtor.start)
        else if head == ``Class.IntCall then pure (ty.appArg!, ``Class.IntCall.invoke)
        else if head == ``Class.Query then pure (ty.appArg!, ``Class.Query.inspect)
        else continue
      let some name := key.constName? | throwError "expected named public law"
      let arity := if head == ``Class.DefaultCtor then 5 else 6
      let used := body.find? fun e => e.isAppOfArity projection arity && e.appArg! == x
      if used.isSome != (body.find? (· == x)).isSome then throwError "indirect law use"
      IO.println s!"law {name} {projection} {used.isSome}"
end Transfer
"""


def identifier(obj):
    return sha256(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def history(version, part):
    """Specialize one proof schema by the two public law names and return kind."""
    name = part.title()
    update, observe, rule = METHODS[version][part]
    shape, op, obs = (f"{name}.{n}" for n in ("shape", update, observe))
    root, provider = part + "History", part + "Provider"
    target = f"""∀ {{p : Program}}, Header.Linked library p →
    ∃ V : Class.Realization {shape}, WithInt p (Class.table V) ∧ Class.DefaultCtor p V ∧
      Class.Query p V {obs} ∧
      ∀ (id : String) (root : Nat) (s t : Class.Cursor {name}.Model)
        (last : End) (code tail : List Stmt) (z : Int),
        Class.Cursor.fold {shape} {op} {obs} id s code = some t →
        Run (Class.table V).book p last [t.binding id root] t.next tail z →
        Run (Class.table V).book p last [s.binding id root] s.next (code ++ tail) z"""
    final = f"(Class.Cursor.finalRead {shape} {obs} id i l pos arg)"
    if rule == "finish":
        args, answer, result = "{z : Int}", f"(answer : {obs}.result t.state = .num z)", "z"
        tail, evidence = f"[.ret (some {final})]", ""
    else:
        args = "{b : Bool} {yes no : Int} {a d : Info}"
        answer = f"""(answer : {obs}.result t.state = boolean b)
    (first : literal a yes = .num yes) (second : literal d no = .num no)"""
        tail = f"""[.branch {final} (.block [.ret (some (.lit a yes))]) .skip,
       .ret (some (.lit d no))]"""
        result, evidence = "(if b then yes else no)", "first second "
    banned = "[" + ", ".join("`" + n for n in [*E.BOUNDED, "Theseus.Logic.adequacy"]) + "]"
    proof = f"""
namespace Transfer

theorem completeHistory {{p : Program}} (link : Header.Linked library p)
    {{id pos arg : String}} {{c i l : Info}} {{ss : List Stmt}} {{t : Class.Cursor {name}.Model}}
    {args}
    (entry : Entry p (.seq [.decl ⟨id,.record {shape}.name,false⟩
      (.construct c {shape}.ctor [])] :: (ss ++ {tail})))
    (ty : c.ty = .record {shape}.name) (room : 1 + {shape}.reserve ≤ 2^31)
    (folded : Class.Cursor.fold {shape} {op} {obs} id
      (Class.Cursor.beginAt {shape} 1) ss = some t)
    (ok : {obs}.allowed t.state = true)
    {answer}
    (space : t.next + {obs}.cost t.state + {shape}.cleanup t.state ≤ 2^31) :
    Complete p {result} := by
  obtain ⟨V,clean,start,query,resume⟩ := {root} link
  refine Run.normal (Class.table V).book entry ?_
  refine Run.step (Table.Introduction.lift (start.start ty room) (.refl _)
    (by simp [Table.separate]) (Class.Cursor.order _ _)) ?_
  refine resume id 1 _ t .normal ss _ _ folded ?_
  exact Class.Cursor.{rule} clean query ok answer {evidence}space

run_cmd Lean.Elab.Command.liftCoreM do
  audit "completed" [``completeHistory] {banned}
    [``{root}, ``Class.Cursor.{rule}, ``Table.Destructor.cleanup, ``Run.normal]
  for (thm, required) in [(``{root}, [``{provider}, ``Class.Cursor.resume]),
      (``completeHistory, [``{root}, ``Class.Cursor.{rule}])] do
    let some (.thmInfo info) := (← getEnv).checked.get.find? thm | throwError "missing theorem"
    for dep in required do
      unless info.value.getUsedConstants.contains dep do throwError "no direct edge to {{dep}}"
      IO.println s!"edge {{thm}} {{dep}}"
#print axioms completeHistory
end Transfer
"""
    return target, proof


def source(version, case, units, mod, traversal):
    if mod == "Caller":
        return E.checker(case, units, mod, traversal) + PROJECTIONS
    part = mod.removesuffix("Body").lower()
    target, proof = history(version, part)
    group = dict(units[mod], name=part+"History", type=target,
                 requires=["Transfer."+part+"Provider", CLASS+"Cursor.resume"])
    audit = E.checker(case, {**units, mod: group}, mod, traversal)
    return audit.replace("namespace Transfer\n", "open Theseus.Framework.Automatic\nnamespace Transfer\n") + proof


# Predictions for skipped calls in the three fixed archives. In particular,
# the type of caller still quantifies over every law in these cases.
SKIPPED = {
    "v1": {"PairedStream24": {"Lag.ready", "Ticket.exchange"},
           "PairedStream28": {"Ticket.exchange"}, "PairedStream30": {"Ticket.vacant"}},
    "v2": {"PairedStream30": {"Lifetime.submit"}},
    "v3": {"PairedStream28": {"Array.total"}, "PairedStream30": {"Array.total"}},
}
COUNTS = dict(rounds=3, callers=117, provider_claims=144, providers=9,
              projections=432, used=425, skipped=7)


def parts(version, family):
    return PAIRS[version] if family == "paired" else (family,)


def observation(log, version, case, mod):
    key = case["id"]
    lines = log.splitlines()
    same([line for line in lines if line.startswith("audited ")], ["audited "+mod], "audit marker")
    found = [line for line in lines if line.startswith(("law ", "edge "))]
    if mod == "Caller":
        inactive = SKIPPED[version].get(key, set())
        expected, laws = [], []
        for part in parts(version, case["family"]):
            update, observe, _ = METHODS[version][part]
            for method, projection in (("shape", "DefaultCtor.start"), (update, "IntCall.invoke"),
                                       (observe, "Query.inspect")):
                law = part.title()+"."+method
                used = law not in inactive
                expected.append(f"law Transfer.{law} {CLASS}{projection} {str(used).lower()}")
                laws.append(dict(law="Transfer."+law, projection=CLASS+projection, used=used))
        same(found, expected, f"law applications {version}/{key}")
        return dict(laws=laws)
    part = mod.removesuffix("Body").lower()
    finish = METHODS[version][part][2]
    name = "Transfer."+part
    edges = [[name+"History", name+"Provider"], [name+"History", CLASS+"Cursor.resume"],
             ["Transfer.completeHistory", name+"History"],
             ["Transfer.completeHistory", CLASS+"Cursor."+finish]]
    same(found, ["edge " + " ".join(edge) for edge in edges], f"proof edges {version}/{key}/{mod}")
    return dict(edges=edges, suffix=finish)


def commands(mod):
    here = ["/usr/bin/env", "-C", "{out}"]
    yield "audit", [*here, "lean", "-j1", "-DmaxHeartbeats=25000000", "-DwarningAsError=true",
                    "-R", "{out}", "-o", "Inspect.olean", "Inspect.lean"], "Inspect.olean"
    yield "kernel", [*here, "leanchecker", "-v", mod, "Inspect"], None


def module_files(case_dir, mod, group):
    files = {}
    for name in [mod, *group["closure"]]:
        entry = case_dir / name
        files[name] = {ext: digest(entry / (name+"."+ext)) for ext in ("lean", "olean")}
    return files


def inventory(path, files=(), directories=()):
    same(sorted(p.name for p in path.iterdir()), sorted([*files, *directories]), f"inventory {path}")
    require(not path.is_symlink() and all(not p.is_symlink() and
            (p.is_dir() if p.name in directories else p.is_file()) for p in path.iterdir()),
            f"indirect evidence {path}")


def audit(dest, case_dir, version, case, mod, units, traversal, files, env):
    # Only copy the proven closure, without the archive's other Inspect modules.
    text = source(version, case, units, mod, traversal)
    require(dest.name == mod, "wrong module")
    if env is not None:
        dest.mkdir(parents=True)
        env = dict(env, LEAN_PATH=f"{dest}:{env['LEAN_PATH']}")
        (dest/"Inspect.lean").write_text(text)
        for name in files:
            obj = name+".olean"
            (dest/obj).write_bytes((case_dir/name/obj).read_bytes())
    for name, hashes in files.items():
        same(digest(dest/(name+".olean")), hashes["olean"], name)
    require((dest/"Inspect.lean").read_bytes() == text.encode(), f"changed audit {dest}")
    path = dest/"stages.json"
    if env is not None:
        stages = []
        for job in commands(mod):
            stages.append(E.M.execute(dest, *job, env, E.CLI))
            if stages[-1]["returncode"] or stages[-1]["timeout"]:
                break
        E.write(path, stages)
        require(not stages[-1]["returncode"] and not stages[-1]["timeout"],
                f"failed {dest}/{stages[-1]['stage']}.log")
    inventory(dest, ["Inspect.lean", "Inspect.olean", "stages.json", "audit.log", "audit.rss",
                     "kernel.log", "kernel.rss", *(m+".olean" for m in files)])
    stages = read(path)
    for row, job in zip(stages, commands(mod), strict=True):
        require(E.stage_result(row, job, dest, units[mod], case) is None, f"failed {dest}/{job[0]}")
    report = observation((dest/"audit.log").read_text(), version, case, mod)
    kernels = sorted((dest/"kernel.log").read_text().splitlines())
    same(kernels, sorted(["replaying "+mod, "replaying Inspect"]), f"kernel log {dest}")
    return dict(case=case["id"], module=mod, inputs=files, source=digest(dest/"Inspect.lean"),
                artifact=digest(dest/"Inspect.olean"), ledger=digest(path), replay=kernels, **report)


def plan(folder, version, src, cli):
    require(version in ("v1", "v2"), "expected an earlier round")
    attempt = read(folder/"inputs.json")["attempt"]
    expected = FIRST_PLAN if version == "v1" else read(H.PROJECT/"transfer/round2/assisted.json")
    same({k: identifier(attempt[k]) for k in ("proofs", "sources", "groups")}, expected,
         f"{version} assisted proof identities")
    report = H.evaluate(folder, src, cli)
    same([report[k] for k in ("round", "mode", "complete", "planned", "automatic_bodies", "automatic_clients")],
         [version+"-initial", "recheck" if version == "v1" else "assisted", 39, 39, 0, 0],
         f"{version} complete assisted archives")
    return read(folder/"archive/sources/cases.json")["cases"], attempt["groups"]


def receipt(folder):
    return {p: digest(folder/p) for p in ("inputs.json", "summary.json")}


def third_ledger(folder, src, cli):
    attempt = read(folder/"inputs.json")["attempt"]
    pin = H.PROJECT/"transfer/round3/initial.json"
    same(digest(pin), THIRD_INITIAL, "third initial proof-plan pin")
    same({k: identifier(attempt[k]) for k in ("proofs", "sources", "groups")},
         read(pin), "third initial identities")
    report = H.evaluate(folder, src, cli)
    same([report[k] for k in ("round", "mode", "planned", "automatic_bodies", "automatic_clients")],
         ["v3-initial", "first", 39, 0, 39], "third pass")
    return attempt, report["complete"]


def third_plan(first, src, cli):
    original, complete = third_ledger(first, src, cli)
    same(original["previous"], None, "third initial predecessor")
    same(complete, 39, "third initial coverage")
    record = dict(initial=receipt(first), initial_complete=complete)
    cases = read(first/"archive/sources/cases.json")["cases"]
    return (first, cases, original["groups"]), record


def collect(folder, version, cases, groups, work, traversal, env):
    callers, histories = [], {}
    out = work / version
    for case in cases:
        key = case["id"]
        units = groups[key]
        mods = ["Caller", *(p.title()+"Body" for p in parts(version, case["family"]))]
        for mod in mods:
            files = module_files(folder/key, mod, units[mod])
            args = out/key/mod, folder/key, version, case, mod, units, traversal, files, env
            if mod == "Caller":
                callers.append(dict(family=case["family"], **audit(*args)))
                continue
            signature = identifier(files)
            if signature not in histories:
                histories[signature] = dict(cases=[], **audit(*args))
            histories[signature]["cases"].append(key)
    jobs = defaultdict(list)
    for job in [*callers, *histories.values()]:
        jobs[job["case"]].append(job["module"])
    inventory(out, directories=jobs)
    for key, modules in jobs.items():
        inventory(out/key, directories=modules)
    return dict(callers=callers, histories=list(histories.values()), receipts=receipt(folder))


def coverage(results):
    counts = Counter(rounds=len(results))
    domains = set()
    for version, data in results.items():
        unions = defaultdict(Counter)
        for caller in data["callers"]:
            counts["callers"] += 1
            group = unions[caller["family"]]
            for entry in caller["laws"]:
                group[entry["law"]] += int(entry["used"])
                counts["projections"] += 1
                counts["used" if entry["used"] else "skipped"] += 1
        require(len(unions) == 4 and all(n > 0 for c in unions.values() for n in c.values()),
                f"incomplete public law coverage {version}")
        data["use_by_family"] = {k: dict(v) for k, v in unions.items()}
        for history in data["histories"]:
            domains.add((version, history["module"]))
            counts["provider_claims"] += len(history["cases"])
    counts["providers"] = len(domains)
    same(dict(counts), COUNTS, "post-score denominator")
    jobs = sum(len(d["histories"]) for d in results.values())
    return dict(counts, history_classes=jobs, replayed=2*(jobs+counts["callers"]))


def verify(work, src, cli, one, two, three, env=None):
    inputs = {v: (folder, *plan(folder, v, src, cli)) for v, folder in (("v1", one), ("v2", two))}
    inputs["v3"], record = third_plan(three, src, cli)
    if env is not None:
        require(src == E.ROOT and cli == E.CLI, "wrong history engine")
        work.mkdir()
    results = {}
    for version, (folder, cases, groups) in inputs.items():
        results[version] = collect(folder, version, cases, groups, work, H.traversal(src), env)
    results["v3"].update(record)
    totals = coverage(results)
    summary = dict(totals=totals, engine=E.engine_id(H.engine(src, cli)), driver=digest(Path(__file__)),
                   rounds=results)
    target = work/"summary.json"
    if env is not None:
        E.write(target, summary)
    inventory(work, ["summary.json"], results)
    same(read(target), summary, "post-score audit")
    return totals


def check(work, src, cli, one, two, three):
    return verify(work, src, cli, one, two, three)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("run", "check"))
    for label in ("round1", "round2", "round3", "work"):
        parser.add_argument(label, type=Path)
    args = parser.parse_args()
    result = verify(args.work.absolute(), E.ROOT, E.CLI, args.round1.absolute(), args.round2.absolute(),
                    args.round3.absolute(),
                    E.environment() if args.mode == "run" else None)
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
