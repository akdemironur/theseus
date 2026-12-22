"""Pure current-parent projections for public invalidation input descriptors.

The caller supplies trusted b1_changes.plan inputs. No launch, cached proof
acquisition, gate binding or execution verdict occurs in this module.
"""
import re

import b1_changes as c
import b1_count as count
import b1_idle as idle
import b1_reset as narrow
import b1_versions as v
import b1_wide as wide

WIDE_USE = "tests/framework/maintenance/WideUse.lean"
WIDE_SHA = "5fcf54a91347e556ee7b7134eea8640987f6849b831575f585d25d1abfe5bb1e"
PREFIX = "OwnerReset.Relocated."
GET_ONLY = ("transitive-include", "valid-substitute", "broken-substitute")
SEED = "original-public-input"
MOVED = "current-as-previous"
ADJACENT = "immediate-same-arm"


def version(files, item):
    c.same(c.key(files), wide.BASE, "six original headers")
    case, h = item["case"], item["history"]
    c.need(case in c.EDIT and h in c.HISTORIES and item["edits"], "version identity")
    name = item["edits"][-1]
    c.same(item, v.selected(files, case[-1].upper(), h, name), "public effective input")
    for unit in item["translations"]:
        c.paths(unit, item["files"])
    return case, h, name


def _get_only(item):
    """Current reset, constructor and destructor. No special treatment of get in the proof."""
    c.need(item["case"] == "edit-b" and item["history"] == "independent"
           and item["edits"] in [[n] for n in GET_ONLY], "not a getter-only B edit")
    source = narrow.INTRO.replace("TAIL", "direct").replace("CHARGE", "2")
    source += narrow.BINDERS.replace("ASK", "[[0,0,1,0,0]]").replace("WANT", "[binding]")
    source += narrow.REBUILD.replace("CHARGE", "2") + "\nend OwnerReset.Relocated.Now\n"
    audit = """import InvReset
import tests.framework.AuditModules
open Lean Theseus.Tests Theseus.Framework.Revalidate
open OwnerReset OwnerReset.Relocated

set_option maxHeartbeats 30000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let blocked := [``Replay.parent,``Pair.editB]
  checkModules env [`InvB,`InvReset] blocked [``Now.selected,``Now.probe,``Now.binders]
  checkPass env [``Now.parent]
    (blocked ++ [``Plan.Checked.use,``checkedOrigin,``Replace.capture,``Replace.newExit])
    [``Pair.invB,``Now.selected,``Now.replacementRule,``Relocated.Checked.nullArm,
     ``Relocated.Checked.pending,``Nested.body,``Nested.teardown,``Replace.liftReplacement,
     ``Relocated.Checked.directTailRule,``Replace.dropOld,``Replace.oldExit]
"""
    exports = ["selected", "replacementRule", "binders", "parent"]
    return ({"InvReset.lean": source, "InvResetAudit.lean": audit},
            {"InvReset": [PREFIX+"Now."+r for r in exports], "InvResetAudit": []})


def _direct_saved(proofs, reports, chrono):
    """Keep the paid three-slot proof, excluding the optional replay comparison."""
    p = proofs["InvReset.lean"]
    exports = list(reports["InvReset"])
    if not chrono:
        retained = narrow.RETAINED.replace("CHARGE", "3")
        c.need(p.count(retained) == 1, "expected original retained control")
        p = p.replace(retained, "")
        c.same(exports[-2:], [PREFIX+"Now.matchesPrior", PREFIX+"Now.retained"], "retained names")
        exports = exports[:-2]
    audit = proofs["InvResetAudit.lean"]
    extra = narrow.ADJ_AUDIT if chrono else narrow.ORIGINAL_AUDIT
    c.need(audit.endswith(narrow.ACTIVE+extra), "changed reset audit")
    audit = audit[:-len(extra)]
    if chrono:
        audit = audit.replace("import InvAdjacent\n", "import InvReset\n").replace(
            "[`InvB,`InvReset,`InvPrevious,`InvPreviousReset,`InvAdjacent]", "[`InvB,`InvReset]")
    c.need("InvPrevious" not in audit and "InvAdjacent" not in audit and
           "theorem retained" not in p and "theorem undercharged" in p, "old proof leaked")
    return {"InvReset.lean":p,"InvResetAudit.lean":audit}, {"InvReset":exports,"InvResetAudit":[]}


def _imports(ordered, proofs):
    done = set()
    rows, support = {}, []
    for mod in ordered:
        c.need(mod not in done, "repeated module "+mod)
        path = mod+".lean"
        imports = ["Theseus.Declarations"] if path not in proofs else re.findall(
            r"^import (\S+)$", proofs[path], re.M)
        for dep in imports:
            if dep in ordered or dep.startswith("Inv"):
                c.need(dep in done, "unresolved or late import "+dep)
            elif dep not in support:
                support.append(dep)
        done.add(mod)
        rows[mod] = imports
    return dict(imports=rows, support=support)


def material(files, item, consumer, *, supplement=False):
    """One isolated parent root. 'supplement' is only for the two saved-local comparisons."""
    case, history, name = version(files, item)
    chrono = history == "chronological"
    saved = case=="edit-b" and name=="add-local-and-charge"
    c.need(type(supplement) is bool and (not supplement or saved), "no such parent comparison")
    original = item["translations"][0]
    unit = original
    alias = earlier = pinned = extra = None
    prior = []
    current = item["input"]
    if case == "edit-a":
        proofs, reports = count.sources(item), count.roster(item)
        bad = "same-signature-operator" in item["edits"]
        family = "count"
        claim = dict(pointer="signed-raw-client", update="assignment" if
                     "reachable-definition" in item["edits"] else "increment",
                     object="counterexample" if bad else "signed-object-client", guardBase="Pair.a")
    else:
        claim = dict(nullSlots=8 if item["wide"] else 7, replacementSlots=3 if item["savedLocal"] else 2,
                     receiver="two-field" if item["wide"] else "one-field", target="freed")
        if idle.EDIT in item["edits"]:
            family = "idle"
            unit, proofs = idle.material(files, item)
            reports = {"IdleParent":idle.roster(item["wide"]), "IdleAudit":[]}
            pinned = idle.PINS[history,name]
            claim.update(target="retained-counterexample", guardBase="Pair.b")
        elif name == "change-layout":
            family = "wide"
            unit, proofs = wide.material(files, item)
            reports = wide.reports(item)
            c.same(c.digest(consumer.encode()), WIDE_SHA, "reviewed consumer")
            proofs = {**proofs,"WideUse.lean":consumer}
            pinned = wide.PINS[history][1]
            claim.update(getterSlots=1)
        elif name in GET_ONLY:
            family = "reset-get-only"
            proofs, reports = _get_only(item)
        else:
            family = "reset"
            previous = v.selected(files, "B", history, "move-site") if chrono and saved else None
            unit, proofs = narrow.material(files, item, previous)
            reports = narrow.reports(item)
            claim.update(guardBase="Pair.b")
            if unit["module"]=="InvPrevious":
                # This is the *current* chronological move. The getter's
                # InvPrevious would be a different, preceding rename.
                alias = MOVED
                c.same(unit, dict(original,module="InvPrevious",program="Pair.previous"), "moved alias")
                claim.update(capture=PREFIX+"Past.origin")
            if saved and not supplement:
                extra = "adjacent" if chrono else "retained"
                proofs, reports = _direct_saved(proofs, reports, chrono)
            elif supplement and chrono:
                # Reconstitute precisely the prior two modules. Keep the old
                # audit OUT of this graph, it would shadow today's audit.
                oldunit, old = narrow.before(previous)
                c.same(previous["input"], item["predecessor"], "immediate moved input")
                c.same(oldunit, dict(previous["translations"][0],module="InvPrevious",
                                     program="Pair.previous"), "old alias")
                alias, earlier = ADJACENT, previous["input"]
                prior = ["InvPrevious", "InvPreviousReset"]
                proofs = {**old,**proofs}
                reports = {"InvPreviousReset":narrow.reports(previous)["InvPreviousReset"], **reports}
                claim.update(parent=PREFIX+"Adjacent.parent", priorCharge=2)
            elif supplement:
                claim.update(parent=PREFIX+"Now.retained", seed="Pair.b", origin=PREFIX+"checkedOrigin")
    if alias!=MOVED:
        c.same(unit, original, "parent input")
    c.same(list(proofs), [m+".lean" for m in reports], "proof order")
    order = prior + [unit["module"]] + [m for m in reports if m not in prior]
    aliases = None
    if alias:
        aliases = dict(kind=alias, input=earlier or current, unit=oldunit if earlier else unit)
    graph = _imports(order, proofs)
    return dict(case=case, history=history, edit=name, input=current, predecessor=item["predecessor"],
                family=family, claim=claim, getter=item["getter"], policy=item["policy"],
                units=item["translations"], currentModule=unit["module"], alias=aliases,
                nativePin=pinned, supplement=supplement, extra=extra, priorModules=prior,
                compile=[m for m in order if m not in prior], order=order, sources=proofs,
                reports=reports, **graph)


def descriptor(work):
    """Data-only summary. Candidate proof texts remain available via material."""
    payload = {k:v for k,v in work.items() if k!="sources"}
    payload["sources"] = {name:c.digest(text.encode()) for name,text in work["sources"].items()}
    return dict(payload, seal=c.key(payload))


def inventory(files, consumer):
    """All public versions in matrix order, distinct even at coincident effective inputs."""
    rows = []
    for case, edits in c.EDIT.items():
        for h in c.HISTORIES:
            previous = None
            for edit in edits:
                item = v.selected(files,case[-1].upper(),h,edit)
                direct = material(files,item,consumer)
                other = None
                if direct["extra"]:
                    other = material(files,item,consumer,supplement=True)
                    if h=="chronological":
                        c.same(previous["alias"]["kind"], MOVED, "moved predecessor")
                        c.same(previous["alias"]["unit"], other["alias"]["unit"], "prior import")
                        c.same(previous["input"],other["alias"]["input"], "prior effective identity")
                        c.same(previous["sources"]["InvPreviousReset.lean"],
                               other["sources"]["InvPreviousReset.lean"],"prior module bytes")
                rows.append(dict(direct=descriptor(direct),supplement=descriptor(other) if other else None))
                previous = direct
    c.same(len(rows),38,"parent version count")
    return rows


def controller(bundle, consumer):
    """Join static getter worker material to parent paths, never infer parent success.

    As in b1_invalidations, derive bundle independently with b1_changes.plan.
    The supplemental paths are listed for review, including alternatives
    that must be excluded from a fresh worker's search path.
    """
    import b1_invalidations as a
    files = bundle[1]["edit-a","independent"]["files"]
    paths = inventory(files, consumer)
    entries, captures = [], {}
    for i, (row,work) in enumerate(a.directions(bundle)):
        role = row["role"]
        slot = role["slot"]
        direct = paths[i//4]["direct"]
        c.same([slot[k] for k in ("case","history","edit")]+[role["after"],role["before"]],
               [direct[k] for k in ("case","history","edit","input","predecessor")],"parent owner")
        c.same(work["units"], direct["units"],"same current translations")
        c.same(work["options"],direct["policy"],"same current policy")
        c.same(row["program"],c.key(work),"getter material")
        key, prefix = role["key"], slot["slot"]
        prior = role["predecessor"]
        extra = paths[i//4]["supplement"]
        candidate = None
        if extra and slot["arm"]!="fresh":
            if extra["alias"]:
                c.need(prior in captures,"missing immediately previous parent")
                moved = captures[prior]
                c.same([moved["input"],moved["unit"]], [role["before"],extra["alias"]["unit"]],
                       "previous owner")
                if work["previous"] is not None:
                    c.same(work["previous"],moved["unit"],"earlier translation descriptor")
                source = dict(role=prior, kind=ADJACENT, modules=extra["priorModules"])
            else:
                c.same(prior,None,"independent predecessor")
                source = dict(role=None, kind=SEED, origin=extra["claim"]["origin"])
            candidate = dict(seal=extra["seal"], folder=prefix+"/comparison", source=source)
        if direct["alias"]:
            c.same(direct["alias"]["kind"],MOVED,"direct current alias")
            if work["previous"] is not None:
                c.need(work["previous"]!=direct["alias"]["unit"],"current/prior alias collision")
            captures[key] = direct["alias"]
        entries.append(dict(key=key, version=i//4, getter=row["program"], current=direct["seal"],
                            folder=prefix+"/parent", earlierGetter=work["previous"] is not None,
                            candidate=candidate))
    c.same(len(entries),152,"direction count")
    return dict(schema="theseus.b1-public-enclosing/1",versions=paths, directions=entries,
                status="static-routing-only",bound=[],acceptance=False)


def check_native(files, item, consumer, current, parent, *, supplement=False, earlier=None):
    """Compare raw standalone translations under explicit names.

    current is the independently authenticated getter standalone, not its prior.
    parent maps exact module names to raw text, including any required old import.
    earlier is the immediately preceding current standalone, if required.
    This validates envelopes and comparisons only, never translator correctness.
    """
    w = material(files,item,consumer,supplement=supplement)
    c.need(type(parent) is dict and type(current) is str and
           all(type(x) is str for x in parent.values()),"raw native texts")
    c.same(sorted(parent),sorted(w["priorModules"][:1]+[w["currentModule"]]),"parent translations")
    ref = c.native_text(w["units"][0],current,item["files"])
    alias = w["alias"]
    c.same(earlier is not None,bool(w["priorModules"]),"prior translation requirement")
    if w["currentModule"] != "InvPrevious":
        c.same(parent[w["currentModule"]],current,"current standalone bytes")
    if w["nativePin"]:
        c.same(ref["source"],w["nativePin"],"reviewed full standalone")
    result = dict(standalone=ref)
    if alias:
        if alias["kind"]==MOVED:
            owner, expected = item, ref
        else:
            owner = v.selected(files,"B","chronological","move-site")
            c.same(owner["input"],item["predecessor"],"earlier current")
            c.need(type(earlier) is str,"earlier native bytes")
            expected = c.native_text(owner["translations"][0],earlier,owner["files"])
        alternate = c.translation_envelope(alias["unit"],parent["InvPrevious"],owner["files"],"Pair.previous")
        for field in ("body","declarations"):
            c.same(alternate[field],expected[field],"alias "+field)
        result["alias"] = alternate
    return result


def check_projection(files,item,consumer,proofs,stdout,*,supplement=False):
    """Exact source and axiom-line comparison only. No inferred kernel or supervisor success."""
    w = material(files,item,consumer,supplement=supplement)
    c.same(proofs,w["sources"],"enclosing projection")
    c.need(type(stdout) is dict,"missing projection outputs")
    c.same(sorted(stdout),sorted(w["reports"]),"module reports")
    for mod,names in w["reports"].items():
        text = stdout[mod]
        c.same(text,"".join(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                            for name in names),"root report "+mod)
    return descriptor(w)["seal"]
