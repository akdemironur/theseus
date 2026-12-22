"""Source-only checks. Supply the two arguments accepted by hidden.py."""
from pathlib import Path
import runpy
import sys

h = runpy.run_path(str(Path(__file__).with_name("hidden.py")))
file, require = h["file"], h["require"]


def reject(reason, fn, *args):
    try:
        fn(*args)
    except ValueError as exc:
        require(str(exc).startswith(reason), f"{exc} instead of {reason}")
        return
    raise ValueError("accepted " + reason)


def edit(value, old, new):
    require(old in value, "target of mutation")
    return value.replace(old, new, 1)


def test(native, entry):
    report = h["report"](native, entry)
    check = lambda s: tuple(report[s][k]["tokens"] for k in ["mechanical", "authored", "total"])
    require(check("positive") == (42, 456, 588) and check("openWithSupport") == (4368, 6466, 7014)
            and check("positiveWithSupport") == (5802, 8310, 9009) and
            check("jointReviewed") == (7195, 10898, 22001), "comparison")
    require(report["rowCount"] == 36 and len(report["calls"]) == 9 and
            report["answer"] == 20120111 and not report["acceptance"], "program")
    require(check("rowChecks") == (58, 68, 4988) and
            report["addedModules"]["LinkedRows"]["price"]["total"] == dict(tokens=228, lines=30),
            "row prices")
    scopes = report["scopes"]
    for field in ("files", "lines", "tokens"):
        require(scopes["provider"][field] + scopes["addConsumer"][field] == scopes["union"][field]
                == scopes["consumer"][field] + scopes["addProvider"][field], "overlap")
    pins = {m["path"]: m["sha256"] for m in report["addedModules"].values()}
    require(h["inventory"](pins) == h["PIN"] != h["inventory"](pins | {file("HiddenLink"): "0"*64}), "pin")
    previous, _, base, text, book, sites = h["load"](native, entry)
    meter = runpy.run_path(base["METER"])
    prices = runpy.run_path(base["PRICES"])
    table = runpy.run_path(str(h["HERE"] / "stack.py"))["review"](text)
    clean = {p: meter["strip_comments"](v, ".lean") for p,v in text.items() if p.endswith(".lean")}
    old = previous["closure"]({p:v for p,v in clean.items() if p not in pins})
    for m, extra, why in [
        ("StackConsumer", "StackRepresentation", "consumer visibility"),
        ("HiddenClient", "OpenWitness", "consumer visibility"),
        ("StackLibrary", "StackProgram", "provider visibility"),
        ("HiddenInstall", "StackConsumer", "installer visibility"),
        ("StackIsolation", "OpenModel", "control isolation")]:
        p = file(m)
        reject(why, h["closure"], clean | {p: f"import {extra}\n" + clean[p]}, old)
    p = file("LinkedRows")
    reject("joint inputs", h["closure"], clean | {p: edit(clean[p],"import StackIsolation\n","")}, old)
    for m,a,b,why in [
        ("StackContract", "else (xs, 0)", "else (xs, 1)", "changed public contract"),
        ("StackRepresentation", "2 * encode", "3 * encode", "changed representation"),
        ("HiddenTable", "∃ states code", "∀ states code", "public boundary"),
        ("HiddenClient", "cpp_hidden_client", "push_zero", "specialization"),
        ("StackConsumer", "namespace", "attribute [simp] arbitrary\nnamespace", "registration"),
        ("StackCalls", "5, 5, 0", "5, 5, 1", "row transcript"),
        ("ProviderRows", "rows.size == 36", "rows.size == 35", "provider inspections"),
        ("ProviderRows", "      matchRow binders", "      if verbose then matchRow binders", "provider inspections"),
        ("ProviderRows", "BitStack.api true", "BitStack.api false", "provider inspections"),
        ("LinkedRows", "Abstract.api false", "BitStack.api false", "provider inspections"),
        ("LinkedRows", "``Abstract.classified, ``witness", "``Abstract.classified", "audit LinkedRows")]:
        p = file(m)
        reject(why, h["boundary"], text | {p:edit(text[p],a,b)}, clean | {p:edit(clean[p],a,b)}, table)
    for m,a,b,why in [
        ("HiddenLink", "10:T", "10:S", "invocation"),
        ("StackRepresentation", "9:R", "9:S", "role"),
        ("HiddenClient", "91:T", "91:Z", "role"),
        ("ProviderRows", "117:Z", "117:S", "role"),
        ("LinkedRows", "15:Z", "15:S", "role"),
        ("LinkedRows", "30:S", "29:S", "invalid span"),
        ("HiddenSequences", "57:S:setup", "", "unpriced tail")]:
        reject(why, h["partition"], base, meter, prices, clean, book, sites | {m:edit(sites[m],a,b)})
    print("Checked static prices, scope, inventory, observations, mutations and interval coverage")


if __name__ == "__main__":
    test(*map(Path, sys.argv[1:]))
