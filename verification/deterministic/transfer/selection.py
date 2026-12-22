"""Phase 12 proposal reader. Metadata consistency only. No transfer source, draw or execution."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
MATRIX = "3be08a162ac4c81660537a387d71e974cb8b8189be70f120243e752a769a293d"
PANEL = "1ff15aac6de8fd6f4553a1734cf3a3cf1862a7f14cdcf9f2c8a0508e7ab73394"
SCRIPT = "458857079bc06396e27ff8b1980b789a012b6913ea31447d4182a4a0690d6caf"
LIBS = ["new-layout", "new-owner", "new-failure"]
LOOPS = [f"new-loop-{n}" for n in range(1, 5)]
CLIENT = "new-client"
SLOTS = LIBS + LOOPS
ROSTER = SLOTS + [CLIENT]
LOCK = ("procedure fragment classes oracleDesign limits scoring failureRules engine rules extensions "
        "dependencies tactics examples measurement fallback adoption visibleInputs grammar lawPolicy "
        "fuel priority math fingerprintPolicy")
PRINTS = "source normalized flow obligations"
INPUTS = "includes inputs model assumptions expected room dependencies options proofs roles"
CHECKS = "unseen domain category material independentOracle"
POPS = "comparison preservation development generated public predecessors providers otherSeen"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def exact(row, keys, label):
    keys = keys.split() if isinstance(keys, str) else keys
    require(type(row) is dict and row.keys() == set(keys), label + " fields")


def digest(value):
    body = json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return sha256(body.encode()).hexdigest()


def pin(value):
    require(type(value) is str and re.fullmatch("[0-9a-f]{64}", value), "digest")


def token(value):
    require(type(value) is str and re.fullmatch("[a-z0-9][a-z0-9._-]{0,95}", value), "identifier")


def hashes(row, names):
    exact(row, names, "hash bundle")
    for value in row.values():
        pin(value)


def read(path):
    def pairs(items):
        obj = dict(items)
        require(len(items) == len(obj), "duplicate key")
        return obj

    def bad(_):
        raise ValueError("non-integer")

    require(path.is_file() and not path.is_symlink(), "metadata file")
    with path.open("rb") as stream:
        data = stream.read(8_388_609)
    require(len(data) <= 8_388_608, "metadata size")
    return json.loads(data.decode(), object_pairs_hook=pairs, parse_float=bad, parse_constant=bad)


def check_script():
    rows = []
    root = HERE.parents[2]
    for mod in ["PublicCalls", "PublicEntry", "PublicTrace"]:
        rel = f"tests/framework/transfer/{mod}.lean"
        path = root / rel
        require(path.resolve(strict=True) == path and path.is_file(), "script path")
        rows.append(f"{sha256(path.read_bytes()).hexdigest()}  {rel}\n")
    require(sha256("".join(rows).encode()).hexdigest() == SCRIPT, "public script bytes")


def public():
    def load(file, expected):
        path = HERE.parent / file
        require(sha256(path.read_bytes()).hexdigest() == expected, "public policy pin")
        return read(path)

    matrix = load("matrix/plan.json", MATRIX)
    panel = load("panel/direct-v1.json", PANEL)
    rows = {row["id"]: row for row in matrix["rows"]}
    for name, ids in [("providers", LIBS), ("combined-transfer", [CLIENT]), ("loop-transfer", LOOPS)]:
        require(rows[name]["applications"] == ids and rows[name]["protocol"] == "first", "matrix roster")
    require(matrix["launch"] == panel["revision"], "launch")
    public_cases = {case for case, spec in matrix["cases"].items()
                    if spec["cohort"] in {"public", "maintenance", "tutorial"} and spec["family"] != "replay"}
    return rows, panel, public_cases


def prior(history, rows, panel, public_cases):
    exact(history, POPS, "exclusions")
    seen = {key: set() for key in PRINTS.split()}
    families, prior_ids = set(), set()
    for pop, records in history.items():
        require(type(records) is list and (records or pop == "otherSeen"), "population " + pop)
        keys = set()
        for row in records:
            exact(row, "key family fingerprints", "exclusion")
            token(row["key"])
            token(row["family"])
            families.add(row["family"])
            keys.add(row["key"])
            hashes(row["fingerprints"], PRINTS)
            for key in seen:
                seen[key].add(row["fingerprints"][key])
        prior_ids.update(keys)
        if pop in panel["historical_rows"]:
            require(len(keys) == panel["historical_rows"][pop], "historical coverage")
        if pop == "comparison":
            require(keys == {row[0] for row in panel["cases"]}, "comparison coverage")
        if pop == "public":
            require(set(rows["infer"]["applications"]) <= keys, "six development loops")
            require(public_cases <= keys, "development coverage")
        if pop == "generated":
            require(len(keys) == panel["generated"]["rows"] and
                    len({r["fingerprints"]["source"] for r in records}) == panel["generated"]["sources"],
                    "generated coverage")
    return seen, families, prior_ids


def register(seen, fp):
    hashes(fp, PRINTS)
    reasons = []
    for name, previous in seen.items():
        if fp[name] in previous:
            reasons.append("same-" + name)
        previous.add(fp[name])
    return reasons


def validate(doc, policy_pin, journal_pin, lock_pin=None):
    return _validate(doc, policy_pin, journal_pin, lock_pin, publication_only=False)


def validate_publication(doc, policy_pin, publication_pin, lock_pin):
    """The three public seals must be available before requesting a score."""
    pin(lock_pin)
    return _validate(doc, policy_pin, publication_pin, lock_pin, publication_only=True)


def _validate(doc, policy_pin, journal_pin, lock_pin, *, publication_only):
    check_script()
    rows, panel, public_cases = public()
    exact(doc, "policy events", "document")
    p = doc["policy"]
    exact(p, "schema matrix panel lock actors contracts script pool families exclusions", "policy")
    require(p["schema"] == "theseus.transfer.selection/1" and p["matrix"] == MATRIX and
            p["panel"] == PANEL and digest(p) == policy_pin, "policy seal")
    hashes(p["lock"], LOCK)
    lock_sha = digest(p["lock"])
    if lock_pin is not None:
        pin(lock_pin)
        require(lock_pin == lock_sha, "public Git lock")
    hashes(p["contracts"], LIBS[:2])
    require(p["script"] == SCRIPT, "public script pin")
    actors = p["actors"]
    exact(actors, "selector verifier client team", "actors")
    team = actors["team"]
    require(type(team) is list and team, "team")
    for who in team + [actors[k] for k in ("selector", "verifier", "client")]:
        token(who)
    require(len(team) == len(set(team)) and {actors[k] for k in ("selector", "verifier", "client")} <= set(team),
            "authorship roster")
    seen, prior_families, prior_ids = prior(p["exclusions"], rows, panel, public_cases)
    families = p["families"]
    require(type(families) is list and len(families) == 2, "two families")
    for family in families:
        token(family)
    require(len(set(families)) == 2 and not prior_families.intersection(families), "family overlap")
    exact(p["pool"], SLOTS, "pool")
    for origins in p["pool"].values():
        exact(origins, "external fallback", "provenance")
        require(type(origins["external"]) is list and len(origins["external"]) <= 128, "ordered pool")
        for value in origins["external"] + [origins["fallback"]]:
            pin(value)
        require(len(set(origins["external"])) == len(origins["external"]) and
                origins["fallback"] not in origins["external"], "repeated provenance")

    events = doc["events"]
    require(type(events) is list and len(events) <= 4096, "event count")
    cursor, chain, receipts = 0, policy_pin, set()

    def event(kind):
        nonlocal cursor, chain
        require(cursor < len(events), "missing " + kind)
        row = events[cursor]
        exact(row, "kind previous evidence data", "event")
        require(row["kind"] == kind and row["previous"] == chain, "order " + kind)
        pin(row["evidence"])
        require(row["evidence"] not in receipts, "reused receipt")
        receipts.add(row["evidence"])
        cursor += 1
        chain = digest(row)
        return row["data"]

    require(event("contracts") == p["contracts"], "contract seal")
    script = dict(script=p["script"], author=actors["client"], contracts=p["contracts"],
                  allowed=p["lock"]["visibleInputs"])
    require(event("script") == script, "script seal")
    require(event("publication") == policy_pin, "publication")
    if publication_only:
        require(cursor == len(events) and chain == journal_pin, "publication prefix")
        return dict(scope="published-metadata-only", transferCredit=0,
                    lockSha256=lock_sha, publication=chain)
    stack = event("public-score")
    exact(stack, "engine stack", "public score")
    require(stack["engine"] == p["lock"]["engine"] and stack["stack"] in ["recorded", "miss"], "stack score")

    chosen, rejected, identities, self_authored = {}, [], set(), []
    for slot in SLOTS:
        pool = p["pool"][slot]
        for ordinal, origin in enumerate(pool["external"] + [pool["fallback"]]):
            fallback = ordinal == len(pool["external"])
            c = event("author" if fallback else "inspect")
            exact(c, "slot ordinal origin id family author selfAuthored fingerprints contract oracle "
                     "oracleAuthor specAuthor review checks", "candidate")
            require(c["slot"] == slot and type(c["ordinal"]) is int and c["ordinal"] == ordinal and
                    c["origin"] == origin, "provenance order")
            for key in ("id", "family", "author", "oracleAuthor", "specAuthor"):
                token(c[key])
            for key in ("contract", "oracle", "review"):
                pin(c[key])
            require(c["id"] not in identities, "reused identity")
            identities.add(c["id"])
            require(c["selfAuthored"] is (c["author"] in team), "self-authorship")
            if c["selfAuthored"]:
                self_authored.append(c["id"])
            exact(c["checks"], CHECKS, "eligibility")
            require(all(type(v) is bool for v in c["checks"].values()), "eligibility type")
            reasons = [k for k in CHECKS.split() if not c["checks"][k]]
            reasons.extend(register(seen, c["fingerprints"]))
            if c["id"] in prior_ids:
                reasons.append("known-id")
            if c["selfAuthored"] != fallback:
                reasons.append("authorship")
            if (c["author"] in [c["oracleAuthor"], c["specAuthor"]] or c["oracleAuthor"] == actors["verifier"]
                    or c["oracle"] in [c["fingerprints"]["source"], c["contract"]]):
                reasons.append("independence")
            if slot in p["contracts"] and c["contract"] != p["contracts"][slot]:
                reasons.append("contract")
            if slot in LOOPS and c["family"] != families[LOOPS.index(slot)//2]:
                reasons.append("family")
            if slot in LIBS and (c["family"] in families or
                                  c["family"] in {v["family"] for v in chosen.values()}):
                reasons.append("family")
            decision = event("reject" if reasons else "select")
            require(decision == dict(candidate=digest(c), reasons=reasons), "first eligible decision")
            if not reasons:
                chosen[slot] = c
                break
            rejected.append(dict(id=c["id"], reasons=reasons))
        require(slot in chosen, "unfilled " + slot)

    client = event("instantiate")
    exact(client, [*script, "id", "providers", "fingerprints", "oracle", "oracleAuthor"], "client")
    require(all(client[k] == v for k, v in script.items()) and
            client["providers"] == [chosen[k]["id"] for k in LIBS[:2]], "client linkage")
    token(client["id"])
    token(client["oracleAuthor"])
    pin(client["oracle"])
    require(client["oracleAuthor"] not in [actors["client"], actors["verifier"]] and
            client["id"] not in identities | prior_ids, "client independence")
    require(not register(seen, client["fingerprints"]) and client["oracle"] not in
            [client["script"], client["fingerprints"]["source"]], "client overlap")
    chosen[CLIENT] = client
    self_authored.append(client["id"])

    for slot in ROSTER:
        bound = event("inputs")
        exact(bound, "slot candidate firstClass frozen extra", "inputs")
        task = "providers" if slot in LIBS else "loop-transfer" if slot in LOOPS else "combined-transfer"
        require(bound["slot"] == slot and bound["candidate"] == digest(chosen[slot]) and
                bound["firstClass"] == rows[task]["input"], "input binding")
        hashes(bound["frozen"], INPUTS)
        extra = bound["extra"]
        if slot in LIBS:
            hashes(extra, "header consumer caller boundaryCaller")
            require(extra["header"] != extra["consumer"] and extra["caller"] != extra["boundaryCaller"],
                    "distinct clients")
        elif slot in LOOPS:
            exact(extra, "laws author auditor audit noInvariant noTransition", "law review")
            pin(extra["laws"])
            pin(extra["audit"])
            token(extra["author"])
            token(extra["auditor"])
            require(extra["auditor"] not in [extra["author"], chosen[slot]["author"], actors["verifier"]]
                    and extra["noInvariant"] is True and extra["noTransition"] is True, "law independence")
        else:
            require(extra == script, "client inputs")

    denominator = {slot: chosen[slot]["id"] for slot in ROSTER}
    require(event("retain") == denominator, "positive denominator")
    failures = []
    while cursor < len(events):
        miss = event("failure")
        exact(miss, "slot id stage record", "failure")
        require(miss["slot"] in ROSTER and denominator[miss["slot"]] == miss["id"] and
                miss["stage"] in ["import", "proof", "audit", "link", "replay", "budget"], "failure identity")
        pin(miss["record"])
        failures.append(miss)
    require(chain == journal_pin, "journal seal")
    return dict(scope="proposed-metadata-only", transferCredit=0, stackReport=stack["stack"],
                lockSha256=lock_sha,
                denominator=denominator, rejected=rejected, selfAuthored=self_authored, failures=failures)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("--policy-sha256", required=True)
    parser.add_argument("--journal-sha256", required=True)
    parser.add_argument("--lock-sha256", help="require the same public lock as the Git review")
    args = parser.parse_args()
    try:
        summary = validate(read(args.manifest), args.policy_sha256, args.journal_sha256, args.lock_sha256)
    except (ValueError, OSError, RecursionError) as exc:
        parser.error(str(exc))
    print(json.dumps(summary, sort_keys=True))
