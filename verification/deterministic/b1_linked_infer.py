"""One linked inference proof per slot. Supervisor-only execution, never a gate by itself."""
from pathlib import Path
import json
import os
import re
import sys
import time

ROOT = Path.cwd()
BASE = "verification/deterministic/"
SELF = BASE + "b1_linked_infer.py"
sys.path.insert(0, str(ROOT / BASE))
import b1_infer as n
import b1_links as links
from b1_infer import (AUDIT, CAP, MEASURED, catalog, cov, digest, fields, intval, key, need,
                      replay, same)

SCHEMA = "theseus.b1-linked-infer/1"
SCALARS = {"stride": "Stride", "series": "Series"}
SITES = {"stride":"StrideClient", "series":"SeriesClient", "erase":"InferWipe", "scan":"WindowClient",
         "reverse":"InferTurn", "checksum":"SumClient"}
STEMS = {"explicit": "explicit", "templates": "template", "physical": "physical",
         "mathematical": "math", "with-lemma": "assisted", "no-rank": "rank",
         "no-invariant": "invariant", "no-fields": "fields"}
PREFIX = "Theseus.Tests."
# Six-arm modules are projected by exact declaration boundaries.
# Everything else that is projected, including the two redirected imports,
# is also a reviewed input. All other files are bound by the source roster.
PINS = {
    "SeriesNumeric": "dcb8259bdcaf6620f409936fb4b8589cf06f2a712924282bd41ea6c17634f3c8",
    "SeriesAssisted": "589872f7524e5db965926447d88fba610345e361731eb318d54083c215479796",
    "SeriesPhysical": "33a5cb926cea36ec6a4b48832efd9f710115bdccf80c871aa8c8901bdef76a17",
    "SeriesManual": "1e10a57fb2f3ba166bd28d40c81ca1570372aefd0ea731b8f194aacc3842d295",
    "SeriesAudit": "ae48cb5c343843b11c65a6a2de8c37b2840c9294a2c062ca7fa5459f2fde4778",
    "ChecksumNumeric": "dabd5f7173b05fe57148bfc4cbb19f7a4854bee9f9482071a0b3b941b30f8fa6",
    "ChecksumAssisted": "d492393596c6c6ba43da6e53dcdd0dfa2b443b7257908f52e202bf0a128ad463",
    "ChecksumFrame": "49243ad6d470d8520cfec06d36add3a6356c5fab7a6cd61bd9d6c38d96c741c4",
    "ChecksumAudit": "4383c16cb94cc9e35268552d1ca15a7ff8e914577cb5de441b81101ce6c1a508",
    "StrideNumeric": "8575b195e788ac0b2624ab9572acb365f3063053af98b579f98c50daa10884d3",
    "StrideAssisted": "6025e430e01ab628a4c6dcb82329efd508d1b98bff613e5f513addb5afcc551a",
    "StridePhysical": "96fc78060024e0b16a6b5b669006a564d3ca8ec1a17b3a04d5601a60130666bf",
    "StrideManual": "407630a1489ce789905341ae1d262eab148d591a5526efd41416c56dcd624acf",
    "StrideAudit": "e990991c84dead43b2cabb66a165666bd3ab11b650a36140aa2ac69831649334",
    "ScanNumeric": "c54dcd4a6e9a18f2962d3586be206ca2b0a434b2be30cbf51e61f235675158d3",
    "ScanAssisted": "d0ad679ae0cb2d449441deca817515cf0c40a6f93db029fe17bf298699ab486a",
    "ScanFrame": "31ec8c51c2729632f1da4c8254659c2016075a4c5ff011baac3c344de89c621b",
    "ScanManual": "759ea7714304d5c5e745e76f97c378a1e6e81209d151a7b6d2de101857870797",
    "ScanHelper": "5b7af78d5ac4f73de65dde904cfe5a4da7669a19151a4973b24f4e6662f80d88",
    "ScanAudit": "c0dafae446759b60c2cc19a875e3b495a34c802bc1afd08a3d57eea13f781c86",
    "ReturnedAudit": "333cc251876d435e2c8083e249aae9c80a3c2ca4fa15e62cf325a3ba0a297fbc",
    "EraseNumeric": "a874b805289d8b26d65069ca04dd48c859f153a3419329cab5ad8edb76515e23",
    "TurnNumeric": "d323a60c4eb30961f60d73f3d4e2ebbd19759812ab3d5f7fd71e8573e3ee29c5",
    "EraseAssisted": "db83b09a60a5791f9908920ab45c56bb65917971331dddd7f74e848daf426053",
    "TurnAssisted": "facba054f577b38a9142ea4bd241160f15e539a2d377a90516676d1c408b8b73",
    "TurnPhysical": "526e4410e7cd69ee7c62776d5ebb3b1fd39891291f307b93c8cbf6d0f84e2226",
    "EraseReturned": "9ce4c6657c409afdb38baa8b4861488eb668b95ee0d6cb2740b196e23d9bef7a",
    "ReturnedCells": "7bb440d90bd1417181fb43493a12ec6624c331d00c124cea9e458c83fa53adc9",
}


def numeric(arm):
    return "mathematical" if arm in ("physical", "with-lemma") else arm


def returned(slot):
    return (slot["case"], slot["arm"]) == ("erase", "physical")


def source(slot):
    if slot["case"] == "checksum":
        return "Checksum" + {"physical":"Frame", "with-lemma":"Assisted"}.get(slot["arm"], "Numeric")
    if slot["case"] in SCALARS:
        return SCALARS[slot["case"]] + {"physical":"Physical", "with-lemma":"Assisted"}.get(slot["arm"], "Numeric")
    if slot["case"] == "scan":
        return {"physical":"ScanFrame", "with-lemma":"ScanAssisted"}.get(slot["arm"], "ScanNumeric")
    family = "Turn" if slot["case"] == "reverse" else "Erase"
    if returned(slot):
        return "EraseReturned"
    return family + {"physical": "Physical", "with-lemma": "Assisted"}.get(slot["arm"], "Numeric")


def origin(module):
    return f"{links.DIRECTORY}/{module}.lean"


def read(module):
    raw = (ROOT / origin(module)).read_bytes()
    same(cov.digest(raw), PINS[module], "projection source " + module)
    return raw.decode()


def endpoints(slot):
    site, arm = slot["case"], slot["arm"]
    ns = PREFIX + SITES[site] + "."
    walk = PREFIX + ("Templates.Reverse.executeTurn" if site == "reverse" else "InferWipe.run")
    if site in SCALARS:
        walk = PREFIX+"Infer"+SCALARS[site]+".walk"
    if site == "checksum":
        walk = PREFIX+"SumProof.walk"
    if site == "scan":
        walk = PREFIX + ("PhysicalScan.walk" if arm == "physical" else "Skipped.traverse")
    rank = ("Templates.direct" if arm == "templates" else
            "Remove.manualDrop" if arm in ("no-rank", "explicit") else "Remove.inferDrop")
    stem = ns + STEMS[arm]
    body, main = stem+"Body", stem+"Main"
    if returned(slot):
        body, main = ns+"Returned.body", ns+"Returned.client"
        walk = PREFIX+"TraceBuffer.Run.loop"
    return dict(invariant=PREFIX+"Templates.Facts.init", rank=PREFIX+rank, traversal=walk,
                operation=body, link=main)


def scan_law(arm):
    return "ScanHelper" if arm == "with-lemma" else "ScanManual"


def merge_law(pre, arm):
    """Charge either proof of the prefix law in the method's compilation.
    Import lists are merged, then theorem bodies are copied verbatim.
    """
    law = scan_law(arm)
    text = read(law)
    imports, sep, decl = text.partition("\n\nnamespace Theseus.Tests.Skipped\n")
    need(sep and pre.count("import "+law+"\n") == 1, "missing scan law")
    parts, sep, rest = pre.partition("\n\nnamespace Theseus.Tests.WindowClient\n")
    need(sep and decl.count("#print axioms ") == 1, "unexpected scan declaration")
    copied = decl[:decl.index("#print axioms ")] + "end Theseus.Tests.Skipped\n"
    header = parts.replace("import "+law, imports)
    return (header + "\n\nnamespace Theseus.Tests.Skipped\n" + copied +
            "\nnamespace Theseus.Tests.WindowClient\n" + rest)


def law_name(slot):
    if slot["case"] in SCALARS and slot["arm"] != "physical":
        return PREFIX+SCALARS[slot["case"]]+("Client.generated" if slot["arm"] == "with-lemma" else "History.manual")
    if slot["case"] == "scan" and slot["arm"] != "physical":
        return PREFIX+"Skipped."+("generated" if slot["arm"] == "with-lemma" else "manual")
    if slot["arm"] == "with-lemma":
        return PREFIX+SITES[slot["case"]]+".helper"
    return None


def application(slot):
    """Retain the hand wrapper and exactly one complete method and caller."""
    module, arm = source(slot), slot["arm"]
    text = read(module)
    pre, sep, reports = text.partition("#print axioms ")
    need(sep and reports, "missing report section")
    end = reports[reports.rindex("\nend "):]
    ep = endpoints(slot)
    body, main = ep["operation"], ep["link"]
    ns = body.rsplit(".", 1)[0]
    same(end.strip(), "end " + ns, "projection boundary")
    if module.endswith("Numeric"):
        matches = list(re.finditer(r"^theorem (\w+) ", pre, re.M))
        owners = [STEMS[x]+suffix for suffix in ("Body", "Main") for x in n.NUMERIC]
        shared = [] if slot["case"] in SCALARS else ["hand"]
        same([m[1] for m in matches], [*shared, *owners], "numeric declarations")
        keep = {*shared, *(s.rsplit(".", 1)[1] for s in [body, main])}
        pre = pre[:matches[0].start()] + "".join(
            pre[m.start():end] for m, end in zip(matches, [t.start() for t in matches[1:]]+[len(pre)],
                                                  strict=True) if m[1] in keep)
        same(sorted(re.findall(r"^theorem (\w+) ", pre, re.M)), sorted(keep), "retained arm")
    if slot["case"] in SCALARS and arm in n.NUMERIC:
        # Charge the explicit proof and its hand wrapper beside the selected arm.
        first = SCALARS[slot["case"]]
        law, sep, _ = read(first+"Manual").partition("#print axioms ")
        old = "import "+first+"Manual\n"
        need(sep and pre.startswith(old) and law.count("theorem hand ") == 1, "scalar manual boundary")
        pre = law + "end Theseus.Tests."+first+"History\n" + pre[len(old):]
    if slot["case"] == "scan" and arm != "physical":
        pre = merge_law(pre, arm)
    proof = law_name(slot)
    roots = ([proof] if proof else []) + [body, main]
    return pre.rstrip() + "\n\n" + "".join("#print axioms "+r+"\n" for r in roots) + end


def targets(slot):
    """Keep the exclusion sets even when the alternate proof is absent."""
    site, arm = slot["case"], slot["arm"]
    ep = endpoints(slot)
    yes = list(ep.values()) + ["Templates.Facts.step"]
    no = ("Templates.inferred Templates.same PropagationCases.checked PropagationCases.success "
          "PropagationCases.proposal PropagationControls").split()
    options = {w for _, ns, _ in n.NUMERIC.values() for w in ns.split()}
    methods = n.NUMERIC[numeric(arm)][1].split()
    yes.extend(["Templates.direct", "Basis.start", "Basis.move"] if arm == "templates" else
               ["Remove.assemble", *("Remove."+x for x in methods)])
    no.extend("Remove."+x for x in sorted(options.difference(methods)))
    if arm != "templates":
        no.append("Templates.direct")
    hand = arm != "with-lemma"
    ns = SITES[site]+"."
    if site != "scan" and site not in SCALARS:
        (no if hand else yes).append(ns+"helper")
    if site == "series":
        yes.extend(SERIES_CONSUMER)
        yes.extend(("SeriesClient.close SeriesClient.linked Templates.Facts.read Templates.Facts.stop "
                    "InferSeries.install InferSeries.call InferSeries.stepAt InferSeries.checkGuard "
                    "InferSeries.annotated RecurrenceCases.seriesSafe Templates.Series.propagated "
                    "Templates.Series.advance Templates.Series.recover Templates.Series.finish "
                    "Framework.VC.Plan.run RecurrenceActivation.invoke RecurrenceActivation.close "
                    "RecurrenceActivation.frame Framework.Recurrence.Input.execute Indexed.eval_increase "
                    "Header.Linked.function Indexed.Rule.lift").split())
        no.extend(("Templates.Series.invocation Templates.Series.automatic Templates.Series.template "
                   "Templates.Series.traverse Templates.Series.call RecurrenceSeries.invocation RecurrenceSeries.call "
                   "RecurrenceSeries.traverse RecurrenceSeries.guard RecurrenceSeries.body RecurrenceCases.seriesStep "
                   "SeriesInput.witness Library.Execution.witness").split())
        history = "SeriesHistory.ordered SeriesHistory.append SeriesHistory.frame".split()
        manual = "SeriesHistory.hand SeriesHistory.manual SeriesHistory.fold".split()
        generated = "SeriesClient.generated SeriesClient.withLog".split()
        auto = ("SeriesClient.projected SeriesSchedule.ledger SeriesSchedule.push SeriesSchedule.frame "
                "SeriesSchedule.writesAt SeriesSchedule.outside SeriesSchedule.shape Framework.Physical.Edits.frame").split()
        if arm == "physical":
            yes.extend(auto)
            no.extend(history+manual+generated)
        else:
            yes.extend(history+(manual if hand else generated))
            no.extend(auto+(generated if hand else manual))
    elif site == "stride":
        yes.extend(STRIDE_CONSUMER)
        yes.extend(("StrideClient.close StrideClient.linked Templates.Facts.read Templates.Facts.stop "
                    "InferStride.install InferStride.enter InferStride.leave InferStride.stepAt "
                    "InferStride.checkGuard InferStride.annotated Templates.Stride.annotated "
                    "Framework.VC.Plan.run PropagationStride.guard PropagationStride.safe "
                    "Header.Linked.function Indexed.Rule.lift").split())
        no.extend(("Templates.Stride.rule Templates.Stride.automatic Templates.Stride.template "
                   "Templates.Stride.loop PropagationStride.rule PropagationStride.traverse "
                   "PropagationStride.inspect PropagationStride.add StrideInput.witness Library.Execution.witness").split())
        history = "StrideHistory.ordered StrideHistory.append StrideHistory.frame".split()
        manual = "StrideHistory.hand StrideHistory.manual StrideHistory.fold".split()
        generated = "StrideClient.generated StrideClient.withLog".split()
        auto = ("StrideClient.projected StrideSchedule.ledger StrideSchedule.push StrideSchedule.frame "
                "StrideSchedule.changes StrideSchedule.unchanged Framework.Physical.Edits.frame").split()
        if arm == "physical":
            yes.extend(auto)
            no.extend(history+manual+generated)
        else:
            yes.extend(history+(manual if hand else generated))
            no.extend(auto+(generated if hand else manual))
    elif site == "scan":
        yes.extend(("WindowClient.close WindowClient.linked WindowClient.bind Templates.Facts.read "
                    "Applications.Seek.return_value Applications.Seek.finish_call").split())
        yes.extend(SCAN_CONSUMER)
        no.extend(("WhileSearch.scan Templates.Scan.scan Templates.Scan.automatic Templates.Scan.template "
                   "JointSearch.invoke PhysicalScan.generated PhysicalScan.manualRank PhysicalScan.manualFields "
                   "Theseus.Applications.Seek.Objects.dispatch Theseus.Applications.Seek.Operations.traverse "
                   "InferScan.install InferScan.walk InferScan.math InferScan.fixed InferScan.explicitBody "
                   "InferScan.noRank InferScan.noInvariant InferScan.noFields Theseus.Applications.SeekClient.verify "
                   "Theseus.Applications.SeekClient.callAt Library.Search.Spec.framed Library.Search.Spec.call "
                   "WalkInput.witness Library.Execution.witness WindowClient.query").split())
        trace = ("Skipped.provide Skipped.traverse Skipped.history Skipped.push Skipped.account "
                 "InferScan.roomAt InferScan.moveAt Templates.Scan.terminal Framework.VC.Plan.run").split()
        auto = ("PhysicalScan.invoke PhysicalScan.count PhysicalScan.walk Framework.Physical.Checked.advance "
                "Framework.Physical.Checked.stop Framework.Physical.Edits.frame").split()
        manual = ["Skipped.manual", "Skipped.append"]
        generated = ["Skipped.generated"]
        if arm == "physical":
            yes.extend(auto)
            no.extend(trace+manual+generated)
        else:
            yes.extend(trace+(manual if hand else generated))
            no.extend(auto+(generated if hand else manual))
    elif site == "checksum":
        yes.extend(CHECKSUM_CONSUMER)
        yes.extend(("SumClient.close SumClient.install SumClient.release SumClient.linked SumClient.checked "
                    "Library.IntList.implementation SumProof.realize SumProof.execute SumProof.enter SumSteps.iteration "
                    "SumSteps.setLinks SumSteps.checkedPair SumSteps.checkGuard SumProof.memoryEq SumProof.chainEq "
                    "SumProof.outside Framework.Recurrence.Slots.execute RecurrenceCases.checksumSafe "
                    "RecurrenceCases.updated Framework.VC.Plan.run Framework.VC.LoopSite.link "
                    "Templates.Checksum.advance Templates.Checksum.recover Templates.Checksum.retirement "
                    "Templates.Facts.read ChainCompare.restore ChainCompare.divide ChainCompare.segment").split())
        no.extend(("ChainCompare.splitCall Templates.Checksum.invocation Templates.Checksum.automatic "
                   "Templates.Checksum.template Templates.Checksum.call Templates.Checksum.traverse "
                   "InvariantList.invocation InvariantList.call InvariantList.traverse RecurrenceChecksum.invocation "
                   "RecurrenceChecksum.call RecurrenceChecksum.traverse RecurrenceChecksum.body "
                   "RecurrenceChecksum.pairUnderNode PropagationChecksum.traverse AuxiliaryCases.generated "
                   "AuxiliaryChecksum.client AuxiliaryChecksum.restore AuxiliaryChecksum.divide "
                   "AuxiliaryChecksum.replay SumInput.witness Library.Execution.witness InferSplit").split())
        manual = ["SumProof.manualFrame"]
        auto = ("SumProof.inferredFrame SumProof.project InferTurn.changed InferTurn.updates "
                "InferTurn.summary InferTurn.table InferTurn.bounded").split()
        yes.extend(auto if arm == "physical" else manual)
        no.extend(manual if arm == "physical" else auto)
        (yes if hand else no).extend(["ChainCompare.byHand","ChainCompare.carry"])
    elif site == "reverse":
        yes.extend(("ChainCompare.caller Library.IntList.Client.verify Library.IntList.linked "
                    "InferTurn.realize Templates.Facts.read Templates.Reverse.stable Templates.Reverse.advance "
                    "ChainCompare.update AuxiliaryReverse.accumulate").split())
        no.extend(("ChainCompare.realize Templates.Reverse.template Templates.Reverse.automatic "
                   "Templates.Reverse.operation AuxiliaryReverse.operation AuxiliaryReverse.client "
                   "AuxiliaryReverse.update AuxiliaryCases.generated").split())
        no.extend(["Theseus.Applications.Nodes.reversePath", "Theseus.Applications.Nodes.reverse",
                   "Theseus.Applications.Nodes.invoke", "Theseus.Applications.Nodes.implementation",
                   "Theseus.Library.IntList.verified", "Theseus.Library.IntList.implementation",
                   "Theseus.Library.IntList.invoke_spec", "Theseus.Library.IntList.witness",
                   "ChainCompare.byLibrary", "ChainCompare.bySearch"])
        manual = ["InferTurn.manualFrame", "Library.IntList.Ready.reverse_effect",
                  "Library.IntList.Ready.reverse_changes", "Library.IntList.Turn.writes"]
        auto = ["InferTurn."+v for v in "inferredFrame effect changed project updates summary table".split()]
        physical = arm == "physical"
        yes.extend(auto if physical else manual)
        no.extend(manual if physical else auto)
        (yes if hand else no).extend(["ChainCompare.byHand", "ChainCompare.carry"])
    else:
        yes.extend(["EraseHelper.caller", "Templates.Erase.init", "Templates.Erase.advance",
                    "Erase.target", "Erase.program"])
        no.extend(("Templates.Erase.clear Templates.Erase.automatic Templates.Erase.template "
                   "EraseHelper.byHand EraseHelper.bySearch EraseHelper.byLibrary EraseHelper.realize "
                   "EraseHelper.generated EraseHelper.library EraseHelper.witness EraseHelper.sameData "
                   "EraseHelper.oldStep EraseHelper.generatedMain").split())
        no.extend(["Erase.clearAll", "Erase.oneMore", "Erase.remaining", "Theseus.Library.Execution.witness",
                   "InferWipe.Layout.completed", "InferWipe.Layout.execute", "InferWipe.Layout.storeAt"])
        fold = ("InferWipe.run InferWipe.realize EraseHelper.model EraseHelper.write EraseHelper.newest "
                "Framework.Buffer.implement Framework.Buffer.Runs.write").split()
        trace = ("InferWipe.Returned.checked InferWipe.Returned.execute InferWipe.Returned.addWrite "
                 "InferWipe.Layout.advanceData InferWipe.Layout.model TraceBuffer.implement "
                 "TraceBuffer.Run.write TraceBuffer.retire TraceBuffer.forget").split()
        yes.extend(trace if returned(slot) else fold)
        no.extend(fold if returned(slot) else trace)
        (yes if hand and not returned(slot) else no).extend(["EraseHelper.manual", "EraseHelper.fold"])
    for stem in STEMS.values():
        no.extend(ns+stem+s for s in ("Main", "Body") if PREFIX+ns+stem+s not in ep.values())
    if not returned(slot) and site == "erase":
        no.append("InferWipe.Returned")
    def absolute(m):
        if m.startswith(("Theseus.", "Erase.")):
            return m
        return ("Theseus." if m.startswith(("Library.", "Framework.")) else PREFIX) + m
    forbidden = sorted({absolute(m) for m in no} | {"Theseus.Framework.Propagation.infer"})
    return sorted(set(yes)), forbidden


SERIES_CONSUMER = ("SeriesClient.caller SeriesClient.prepare SeriesClient.issued SeriesClient.finish "
                   "SeriesClient.restore Arguments.call1 Indexed.issue_checked Indexed.agreement Indexed.Rule.use").split()

STRIDE_CONSUMER = ("StrideClient.caller StrideClient.prepare StrideClient.issued StrideClient.finish "
                   "StrideClient.rebuild Indexed.wp_call2 Indexed.issue_checked Indexed.agreement Indexed.Rule.use").split()

SCAN_CONSUMER = ("WindowClient.caller WindowClient.single WindowClient.framed WindowClient.finishOne "
                 "Indexed.Invocation.template2 Library.Search.values.split Library.Search.values.join "
                 "Applications.SeekClient.start Applications.SeekClient.leave Applications.SeekClient.convert "
                 "Framework.Aggregate.close").split()


CHECKSUM_CONSUMER = ("SumClient.caller SumClient.entry SumClient.handoff SumClient.compareResult SumClient.join "
                     "SumClient.restore Library.IntList.Caller.push_left Library.IntList.Caller.push_right "
                     "Library.IntList.Caller.early").split()


def checksum_audit(slot):
    text = read("ChecksumAudit")
    pre = text[text.index("namespace Theseus.Tests.SumClient"):text.index("theorem explicitResult")]
    rejection = text[text.index("theorem wrongHead"):text.index("set_option maxHeartbeats 30000000 in")]
    ep = endpoints(slot)
    body, main = ep["operation"], ep["link"]
    required, forbidden = targets(slot)
    blocked = "[" + ", ".join("`"+x for x in forbidden) + "]"
    law = "SumClient.helper" if slot["arm"] == "with-lemma" else "ChainCompare.byHand"
    charge = ("[``Library.IntList.Turn.writes] [``SumProof.inferredFrame,``InferTurn.changed]"
              if slot["arm"] == "physical" else
              "[``SumProof.inferredFrame] [``SumProof.manualFrame,``Library.IntList.Turn.writes]")
    return """import NumericInput
import ChecksumWitness
import ChecksumEffects
import ChainCompareControls
import PropagationControls
import tests.framework.AuditModules

""" + pre + "open Framework.Propagation\n\n" + rejection + f"""theorem exactResult : Observation := exactMain {main}

def Required : Prop := VerifiedMain program (· = 34) (fun _ => False)

set_option maxHeartbeats 25000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let .thmInfo b ← getConstInfo ``{body} | throwError "missing method"
  let .thmInfo h ← getConstInfo ``{main} | throwError "missing call"
  unless Kernel.isDefEqGuarded env {{}} b.type (mkConst ``SumProof.LinkedCall) &&
      Kernel.isDefEqGuarded env {{}} h.type (mkConst ``Required) do
    throwError "different public judgment"
  let .app f x := h.value.eta | throwError "missing operation installation"
  unless f.equal (mkConst ``SumClient.close) && x.eta.equal (mkConst ``{body}) do
    throwError "caller did not consume the selected operation"
  let blocked := {blocked}
  let measured := [``{main}, ``{body}]
  checkPass env [``{main}] blocked {n.names(required)}
  checkModules env [`NumericInput] blocked measured
  checkModules env [`ChecksumCaller,`ChecksumClient,`ChecksumPublic] (blocked ++ measured ++
    [``SumClient.release,``SumProof.execute,``SumProof.realize,``Library.IntList.implementation,
      ``ChainCompare.restore]) {n.names(CHECKSUM_CONSUMER)}
  checkPass env [``witness] (measured ++ [``caller,``SumProof.execute,``SumClient.close]) [``Library.Execution.witness]
  checkPass env [``exactResult] [] [``{main},``witness]
  checkPass env [``{body}] {charge}
  checkPass env [``{law}] (blocked ++ [``List.foldl_flip_cons_eq_append])
    [``List.rec,``AuxiliaryCases.relink.eq_2,``Segments.Shape.rows_append,``List.reverse_cons,``List.append_assoc]
  checkPass env [``site,``selected,``noGhost,``PropagationCases.source,``PropagationControls.stalled,
    ``PropagationControls.overflow,``RecurrenceControls.wrongOrder,``ChainCompare.stale,``ChainCompare.ordered,
    ``ChainCompare.repeatedChild,``SumProof.undercharge,``SumProof.missingReceiver,``SumProof.staleGeneration,
    ``SumProof.preserve] measured [``Physical.Edits.support,``Physical.Edits.frame]
  checkPass env [``wrongHead,``wrongChecksum] measured [``witness]

end Theseus.Tests.SumClient
"""


def scalar_audit(slot):
    family = SCALARS[slot["case"]]
    series = slot["case"] == "series"
    consumer = SERIES_CONSUMER if series else STRIDE_CONSUMER
    text = read(family+"Audit")
    pre = text[text.index("namespace Theseus.Tests."+family+"Client"):text.index("theorem explicitResult")]
    if series:
        controls = """  checkPass env [``ordinary,``wrongOrder,``underpaid,``marginRequired,``noGhost,``PropagationCases.source,
    ``PropagationControls.stalled,``RecurrenceControls.staleStride] measured []
  checkPass env [``updatedRejected,``roundedDown] measured [``witness]"""
    else:
        controls = """  checkPass env [``ordinary,``wrongStride,``marginRequired,``noGhost,``PropagationCases.source,
    ``PropagationControls.stalled,``PropagationControls.changedStride] measured []
  checkPass env [``wrongClamp,``staleCursor] measured [``witness]"""
    required, forbidden = targets(slot)
    blocked = "[" + ", ".join("`"+x for x in forbidden) + "]"
    ep = endpoints(slot)
    body, main = ep["operation"], ep["link"]
    imports = [MEASURED,family+"Witness","PropagationControls","tests.framework.AuditModules"]
    if slot["arm"] == "physical":
        imports.append(family+"Effect")
        if series:
            extra = """  checkPass env [``SeriesSchedule.physicalCall] (blocked ++ measured)
    [``InferSeries.walk,``InferSeries.call,``SeriesSchedule.ledger,``SeriesSchedule.frame]
  checkPass env [``SeriesSchedule.missingSecond] measured [``SeriesSchedule.accounting]
  checkPass env [``SeriesSchedule.staleGeneration] measured [``Physical.Edits.support]"""
        else:
            extra = """  checkPass env [``StrideSchedule.physicalCall] (blocked ++ measured)
    [``InferStride.walk,``InferStride.enter,``InferStride.leave,``StrideSchedule.ledger,``StrideSchedule.frame]
  checkPass env [``StrideSchedule.needLastCheck] measured [``StrideSchedule.accounting]"""
    else:
        path = ["List.rec","List.reverse_cons","List.append_assoc"]
        if slot["arm"] == "with-lemma":
            path.append("List.foldl.eq_2")
        extra = (f"  checkPass env [``{law_name(slot)}] (blocked ++ [``List.foldl_flip_cons_eq_append]) "
                 f"{n.names(path)}\n  checkPass env [``{family}History.wrongOrder] measured []")
    return "".join("import "+m+"\n" for m in imports) + "\n" + pre + f"""theorem exactResult : Observation := exactMain {main}

set_option maxHeartbeats 25000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let .thmInfo b ← getConstInfo ``{body} | throwError "missing method"
  let .thmInfo h ← getConstInfo ``{main} | throwError "missing call"
  unless Kernel.isDefEqGuarded env {{}} b.type (mkConst ``Infer{family}.Linked) &&
      Kernel.isDefEqGuarded env {{}} h.type (mkConst ``Main) do
    throwError "different public judgment"
  let .app f x := h.value.eta | throwError "missing operation installation"
  unless f.equal (mkConst ``{family}Client.close) && x.eta.equal (mkConst ``{body}) do
    throwError "caller did not consume the selected operation"
  let blocked := {blocked}
  let measured := [``{main}, ``{body}]
  checkPass env [``{main}] blocked {n.names(required)}
  checkModules env [`NumericInput] blocked measured
  checkModules env [`{family}Caller,`{family}Public] (blocked ++ measured ++
    [``{family}Client.close,``linked,``Infer{family}.install,``Infer{family}.walk]) {n.names(consumer)}
  checkPass env [``witness] (measured ++ [``caller,``{family}Client.close,``Infer{family}.walk]) [``Library.Execution.witness]
  checkPass env [``exactResult] [] [``{main},``witness]
{controls}
{extra}
end Theseus.Tests.{family}Client
"""


def scan_audit(slot):
    """Use independent selected-source, permission, guard and witness controls."""
    text = read("ScanAudit")
    start = text.index("namespace Theseus.Tests.WindowClient")
    pre = text[start:text.index("theorem explicitResult")]
    rejection = text[text.index("theorem wholeArrayRejected"):text.index("set_option maxHeartbeats 25000000 in")]
    arm = slot["arm"]
    ep = endpoints(slot)
    body, main = ep["operation"], ep["link"]
    required, forbidden = targets(slot)
    blocked = "[" + ", ".join("`"+x for x in forbidden) + "]"
    check = ""
    if arm != "physical":
        path = ["List.rec", "List.reverse_cons", "List.append_assoc"]
        if arm == "with-lemma":
            path.append("List.foldl.eq_2")
        check = (f"  checkPass env [``{law_name(slot)}] (blocked ++ "
                 f"[``List.foldl_flip_cons_eq_append]) {n.names(path)}\n")
    pre += "open Framework.Propagation\n\n"
    return """import NumericInput
import ScanHistory
import ScanWitness
import PhysicalReject
import PropagationControls
import tests.framework.AuditModules

""" + pre + rejection + f"""theorem exactResult : Observation := exactMain {main}

set_option maxHeartbeats 25000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let .thmInfo b ← getConstInfo ``{body} | throwError "missing method"
  let .thmInfo h ← getConstInfo ``{main} | throwError "missing call"
  let .forallE _ _ result _ := (← getConstInfo ``WindowClient.close).type
    | throwError "missing caller"
  unless Kernel.isDefEqGuarded env {{}} b.type (← getConstInfo ``JointSearch.invoke).type &&
      Kernel.isDefEqGuarded env {{}} h.type result do
    throwError "different public judgment"
  let .app f x := h.value.eta | throwError "missing method installation"
  unless f.equal (mkConst ``WindowClient.close) && x.eta.equal (mkConst ``{body}) do
    throwError "caller did not consume the selected operation"
  let blocked := {blocked}
  let measured := [``{main}, ``{body}]
  checkPass env [``{main}] blocked {n.names(required)}
  checkModules env [`NumericInput] blocked measured
  checkModules env [`ScanCaller,`ScanPublic] (blocked ++ measured ++ [``WindowClient.bind,``linked])
    {n.names(SCAN_CONSUMER)}
  checkPass env [``witness] (measured ++ [``caller,``WindowClient.close]) [``Library.Execution.witness]
  checkPass env [``exactResult] [] [``{main},``witness]
{check}  checkPass env [``selected,``ordinary,``wrongWindow,``wrongMode,``Skipped.crossed,``Skipped.wrongOrder,
    ``noGhost,``PropagationCases.source,``PropagationControls.stalled,``PropagationControls.terminal,
    ``PhysicalScan.rejected,``PhysicalScan.wrongFinal] measured []
  checkPass env [``wholeArrayRejected] measured [``witness]

end Theseus.Tests.WindowClient
"""


def audit(slot):
    """Independent witness, kernel dependencies and actual application of the method."""
    site, arm = slot["case"], slot["arm"]
    if site in SCALARS:
        return scalar_audit(slot)
    if site == "checksum":
        return checksum_audit(slot)
    if site == "scan":
        return scan_audit(slot)
    rev = site == "reverse"
    ep = endpoints(slot)
    body, main = ep["operation"], ep["link"]
    required, forbidden = targets(slot)
    control = ["PropagationCases.source", "noGhost", "shape", "PropagationControls.stalled",
               "PropagationControls."+n.CONTROL[site][1]]
    imports = [MEASURED, "PropagationControls", "tests.framework.AuditModules"]
    if rev:
        program, result, witness = "Library.IntList.program", 42, "Library.IntList.witness"
        op_ref, main_ref = "Templates.Reverse.template", "AuxiliaryReverse.client"
        caller, walk = "ChainCompare.caller", "InferTurn.realize"
        imports.append(links.WITNESS)
        if arm == "physical":
            control.extend("InferTurn."+x for x in
                           "preserve missingReceiver staleGeneration underpaid reclaimForbidden".split())
    else:
        program, result, witness = "_root_.Erase.program", 17, "EraseHelper.witness"
        op_ref, main_ref = "Erase.clearAll", "EraseHelper.generatedMain"
        caller, walk = "EraseHelper.caller", "InferWipe.run"
        imports.append("EraseHelperControls")
        if arm == "with-lemma":
            control.extend("EraseHelper."+x for x in
                           "spurious wrongInduction wrongOrientation bounded".split())
        if returned(slot):
            imports.append("LinkedResult")
            control.extend("InferWipe.Returned."+x for x in
                           "wrongGeneration overlap frame underpaid outsidePair aliasedCell".split())
    checks = []
    if arm == "with-lemma":
        path = ["List.rec", "List.append_assoc"]
        path.extend(["AuxiliaryCases.relink.eq_2", "Framework.Segments.Shape.rows_append", "List.reverse_cons"]
                    if rev else ["List.foldl.eq_2", "List.replicate_succ'"])
        checks.append(f"  checkPass env [``{SITES[site]}.helper] (blocked ++ "
                      f"[``List.foldl_flip_cons_eq_append]) {n.names(path)}")
    if rev and arm == "physical":
        checks.append("  checkPass env [``InferTurn.staleGeneration] [``InferTurn.effect,"
                      "``InferTurn.manualFrame] [``Framework.Physical.Edits.support]")
    # The history-carrying arm has its own private tactic macro. Check all
    # mathematical declarations explicitly without auditing Lean syntax primitives.
    if returned(slot):
        roots = ["InferWipe.Returned."+x for x in
                 "scheduled beginAt addWrite Goal execute checked body client".split()]
        checks.append("  checkPass env "+n.names(roots)+" blocked []")
    else:
        checks.append(f"  checkModules env [`NumericInput] blocked [``{main}, ``{body}]")
    blocked = "[" + ", ".join("`"+x for x in forbidden) + "]"
    extra = "\n".join(checks)
    return "".join("import "+x+"\n" for x in imports) + f"""
namespace Theseus.Tests.NumericCheck
open Lean Logic Framework Framework.Propagation PropagationCases

theorem shape : profile .{site} = ⟨1,{n.CASES[site][2]},false⟩ := rfl

theorem noGhost (f : Templates.Facts .{site}) : ¬f.valid ⟨1,0,1,0⟩ := by
  intro h
  have bad : (0 : Nat) = 1*1 := (f.read h).stride
  contradiction

theorem exactResult (o : Outcome) : OutcomeOf {program} o ↔ o = .normal {result} :=
  ⟨VerifiedMain.only {main},fun h => h.symm ▸ {witness}⟩

set_option maxHeartbeats 25000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let .thmInfo b ← getConstInfo ``{body} | throwError "missing method"
  let .thmInfo h ← getConstInfo ``{main} | throwError "missing caller"
  unless Kernel.isDefEqGuarded env {{}} b.type (← getConstInfo ``{op_ref}).type &&
      Kernel.isDefEqGuarded env {{}} h.type (← getConstInfo ``{main_ref}).type do
    throwError "different public judgment"
  let .app f x := h.value.eta | throwError "missing method installation"
  unless f.equal (mkConst ``{caller}) && x.eta.equal (mkConst ``{body}) do
    throwError "caller did not consume the selected operation"
  let blocked := {blocked}
  checkPass env [``{main}] blocked {n.names(required)}
  checkPass env [``{witness}] [``{caller}, ``{walk}, ``{body}, ``{main}] []
  checkPass env [``exactResult] [] [``{main}, ``{witness}]
  checkPass env {n.names(control)} [] []
{extra}

end Theseus.Tests.NumericCheck
"""


def design(folder, slot, support=None):
    """Construct an isolated measured import graph, followed by the audit."""
    need(slot["row"] == "infer" and slot["protocol"] == "compare" and
         slot["case"] in SITES and slot["arm"] in STEMS, "outside linked inference")
    support, native = links.support() if support is None else support
    graph = support.copy()
    data = {MEASURED: application(slot), AUDIT: audit(slot)}
    if returned(slot):
        old = "import EraseReturned\n"
        rest = read("ReturnedCells")
        need(rest.startswith(old) and rest.count(old) == 1, "unexpected cells imports")
        data["LinkedCells"] = "import NumericInput\n" + rest[len(old):]
        audit_text = read("ReturnedAudit")
        old = "import ReturnedCells\n"
        need(audit_text.startswith(old) and audit_text.count(old)==1, "returned audit import")
        data["LinkedResult"] = "import LinkedCells\n"+audit_text[len(old):]
    for m, text in data.items():
        need(m not in graph, "measured name collision")
        deps = re.findall(r"^import (\S+)$", text, re.M)
        if m == MEASURED:
            expected = graph[source(slot)]["imports"]
            if slot["case"] in SCALARS and slot["arm"] in n.NUMERIC:
                manual = SCALARS[slot["case"]]+"Manual"
                same(expected, [manual], "explicit scalar law import")
                expected = graph[manual]["imports"]
            if slot["case"] == "scan" and slot["arm"] != "physical":
                law = scan_law(slot["arm"])
                expected = [dep for name in expected for dep in
                            (graph[law]["imports"] if name == law else [name])]
            same(deps, expected, "edited imports")
        graph[m] = dict(base=str(folder), path=str(folder / (m+".lean")), imports=deps, compile=True)
    case = links.restrict(AUDIT, graph, native)
    order = case["order"]
    i = order.index(MEASURED)
    present = set(case["graph"])
    only = {"LinkedCells", "LinkedResult"} if returned(slot) else set()
    excluded = {"TurnAudit", "EraseAudit", "RemoveSites", "RemoveAudit", "TemplateAudit",
                "ErasePhysical", "LinkedCells", "LinkedResult", *PINS}
    same(sorted(present & excluded), sorted(only), "parallel or stale arm")
    natives = ["Program", "RecurrenceSource", "StrideSource"]
    owners = {"reverse":links.WITNESS, "erase":"EraseHelperControls", "scan":"ScanWitness",
              "stride":"StrideWitness", "series":"SeriesWitness", "checksum":"ChecksumWitness"}
    witnesses = set(owners.values())
    witness = owners[slot["case"]]
    if slot["case"] in SCALARS:
        family = SCALARS[slot["case"]]
        natives.append(family+"Program")
        need(order.index(family+"Caller") < order.index(family+"Install") < i, "scalar comparison boundaries")
        if family == "Series":
            need(order.index("SeriesCaller") < order.index("SeriesStep") < order.index("SeriesInstall"),
                 "series step exposure")
        physical = slot["arm"] == "physical"
        same(family+"Schedule" in order[:i], physical, "physical schedule scope")
        same(family+"History" in order[:i], not physical, "manual history scope")
        same(family+"Effect" in present, physical, "effect control scope")
        if physical:
            need(order.index(family+"Effect") > i, "effect control before application")
    if slot["case"] == "scan":
        natives.append(links.SCAN)
        need(order.index("ScanCaller") < order.index("ScanInstall") < i < order.index("PhysicalReject"),
             "scan comparison boundaries")
    if slot["case"] == "checksum":
        need(order.index("ChecksumCaller") < order.index("ChecksumEntry") <
             order.index("ChecksumInvoke") < order.index("ChecksumLink") < i <
             order.index("ChainCompareControls"), "checksum comparison boundaries")
        same("ChecksumEffects" in order[:i], slot["arm"] == "physical", "checksum effect scope")
        same("ChainCompareManual" in order[:i], slot["arm"] != "with-lemma", "checksum helper scope")
        # Separate importer pair writes this file into the slot directory.
        # The ordinary worker still compiles, inventories and replays it.
        case["overlay"] = case["native"].pop(links.CHECKSUM)
        same(case["overlay"], links.checksum_unit(), "checksum caller unit")
        case["graph"][links.CHECKSUM] = dict(case["graph"][links.CHECKSUM],
            base=str(folder), path=str(folder/SUM_FILE))
    same(sorted(case["native"]), sorted(natives), "native coverage")
    same(sorted(present & witnesses), [witness], "witness scope")
    need({witness, "PropagationControls", *only} <= set(order[i+1:]) and order[-1] == AUDIT,
         "control before application")
    return data, case


def archives(slot):
    if slot["case"] == "checksum":
        return [origin(source(slot)),origin("ChecksumAudit")]
    if slot["case"] in SCALARS:
        family = SCALARS[slot["case"]]
        law = [family+"Manual"] if slot["arm"] in n.NUMERIC else []
        return [origin(m) for m in [source(slot), family+"Audit", *law]]
    if slot["case"] == "scan":
        law = [scan_law(slot["arm"])] if slot["arm"] != "physical" else []
        return [origin(m) for m in [source(slot), "ScanAudit", *law]]
    return [origin(source(slot))] + ([origin("ReturnedCells"),origin("ReturnedAudit")] if returned(slot) else [])


def inputs(case, slot, texts):
    generated = {case["graph"][m]["path"] for m in texts}
    return sorted((set(links.inputs(case)) - generated) | set(archives(slot)) |
                  {SELF, n.SELF, BASE+"b1_order.py", BASE+"b1_coverage.py", "scripts/framework_measure.py"})


def sources(slots):
    """Used by the resolver. Compute the shared support graph once."""
    files, support = set(), links.support()
    expected = [(s, a) for s in SITES for a in STEMS]
    same([(s["case"], s["arm"]) for s in slots], expected, "linked roster")
    for slot in slots:
        texts, case = design(ROOT, slot, support)
        files.update(inputs(case, slot, texts))
    return sorted(files)


def location(root, src):
    n.location(root, src)
    for module, rel in [(sys.modules[__name__], SELF), (links, BASE+"b1_links.py")]:
        same(str(Path(module.__file__).resolve()), str(ROOT / rel), "installed controller")
        same(src["files"][rel]["sha256"], digest(ROOT / rel), "controller revision")


def command(root, src, slot, system):
    out = "linked-" + slot["slot"]
    folder = root/out
    spec = dict(policy=key(slot), lane="serial", revision=src["commit"])
    work = folder/"trial/objects"
    argv = [system["tools"]["lean"]["path"], "-j1", "-R", str(folder), "-o",
            str(work/(MEASURED+".olean")), str(folder/(MEASURED+".lean"))]
    return dict(keys=["slot/"+slot["slot"]], output=out, revision=src["commit"],
                policy=key([spec]), lane="serial", condition=None, argv=argv, env=replay.env(work, system))


def base_slots(matrix):
    return {k: s for k,s in n.rows(matrix).items() if s["row"] == "infer"}


def bind(root, src, slot):
    location(root, src)
    same(slot, base_slots(cov.policies()[1])["slot/"+slot["slot"]], "pinned linked slot")
    need(slot["case"] in SITES, "no independent link")
    return command(root, src, slot, n.environment())


def proposals(root, src, slots, routes, matrix, system):
    """Pure binding for approved base slots, distinct from candidate and promotion."""
    base = base_slots(matrix)
    current = {k:s for k,s in slots.items() if s["row"] == "infer"}
    same([k for k,s in current.items() if s["protocol"] == "compare"], list(base), "infer roster")
    jobs, missing, wave = {}, {}, 0
    for k, s in current.items():
        if s["protocol"] != "compare":
            missing[k] = "promotion requires its own protocol"
            continue
        same(s, base[k], "base inference slot")
        if s["case"] not in SITES:
            missing[k] = "no reviewed linked arm in this controller"
            continue
        job = command(root, src, s, system)
        if routes is not None:
            route = routes[k]
            same([route[f] for f in ("command","output","ordinal")],
                 [key(job),job["output"],0], "approved linked command")
            need(wave < intval(route["wave"], 1), "comparison wave order")
            wave = route["wave"]
        jobs[k] = job
    return jobs, missing


def project(root, src, slots, routes=None):
    location(root, src)
    return proposals(root, src, slots, routes, cov.policies()[1], n.environment())


def approved(release, snapshot, plan, review, pin, root):
    routes = dict(cov.check(release, snapshot, plan, review, pin)["final"])
    lock = cov.read(review, pin)
    src = cov.read(snapshot, lock["snapshot"])["source"]
    _, matrix, panel = cov.policies()
    slots, _ = cov.inventory(matrix, panel, lock["decisions"])
    return src, *project(root, src, slots, routes)


def setup(root, src, slot, job):
    """Rebuild and pin the selected case at both ends of the observation."""
    same(job, bind(root, src, slot), "approved linked job")
    folder = root/job["output"]
    texts, case = design(folder, slot)
    files = {}
    for f in inputs(case, slot, texts):
        p = ROOT/f
        need(p.resolve() == p and p.is_relative_to(ROOT), "indirect source " + f)
        files[f] = digest(p)
        same(files[f], src["files"][f]["sha256"], "snapshot source " + f)
    system = n.environment()
    for tool in system["tools"].values():
        tool["sha256"] = digest(Path(tool["path"]).resolve(strict=True))
    for path in system["roots"]:
        base = Path(path)
        need(base.is_dir() and not any(os.path.lexists(base/catalog.obj(m)) for m in case["graph"]),
             "external module shadowing")
    pins = replay.support_pins(dict(cases={"linked":case}))
    generated = {m:cov.digest(text.encode()) for m,text in texts.items()}
    return folder, texts, dict(case=case, files=files, generated=generated, limits=CAP,
                               system=system, pins=pins)


def goals(slot):
    """These sources open Remove but not PropagationCases, unlike the numeric-only reader."""
    profile = "(PropagationCases.profile PropagationCases.Loop." + slot["case"] + ")"
    def omitted(field):
        return [f"Initial ({field} {profile})", f"Preserve {profile} ({field} {profile})"]
    return {"omit_rank": ["Descent "+profile], "omit_invariant": omitted("Cap"),
            "omit_fields": omitted("Fields"), "infer_all": []}[n.NUMERIC[numeric(slot["arm"])][0]]


# Reviewed 4.37.1 output, excluding whitespace and the measured heartbeat
# count. Include the chosen generalization, rejected goals and rewrite paths.
AUXILIARY = {
    "series": "9a5402bfa84e4dd5c269d2d7cff24c14e2668e58910d4966c249025afc572d4e",
    "checksum": "1da81570fa675e80f40c503823d41e49b91a5265893f3c1d10bd97496dfc487a",
    "stride": "a7861b2529c60925863c3112b9b594e164e608801b449b09710940335919abd4",
    "scan": "d1d90432bc5a0ea9284bda193ca0ac43346553f3da5eedc08eb1ba64ca3cdd0a",
    "erase": "6fa8e8a808bf1f393eb52ab1064a2926ed278ae303db46cca34253ef20077dff",
    "reverse": "ffc9ecf3d4f1dcf4aa4faa7b2c1d82ab2e99d94258cfd8021f4003ab9438556f",
}


def auxiliary(site, lines):
    """Validate the successful search, diagnostic bounds and observed failures.
    Exact pretty-printed generalized terms remain hashed. The downstream kernel
    dependency audit, not a pretty-printed term, establishes helper use.
    """
    rev = site in {"reverse","checksum"}
    winner, contexts, head = ((3, 1, "Theseus.Tests.AuxiliaryCases.relink") if rev else
                              (1, 0, "List.foldl"))
    discarded, unused = ([0,1,2,4], [5]) if rev else ([0], [])
    trace = ("step Theseus.Tests.AuxiliaryCases.relink.eq_2 tailIH List.reverse_cons "
             "Theseus.Framework.Segments.Shape.rows_append Theseus.Framework.Segments.Shape.rows.eq_2 "
             "Theseus.Framework.Segments.Shape.rows.eq_1 Theseus.Framework.Segments.Shape.front.eq_1 "
             "Theseus.Framework.Segments.Shape.front.eq_2 List.append_nil List.append_assoc" if rev else
             "step List.foldl.eq_2 tailIH List.length_cons List.replicate_succ' List.append_assoc")
    if site == "scan" or site in SCALARS:
        trace = "step List.foldl.eq_2 tailIH List.reverse_cons List.append_assoc"
    text = " ".join(" ".join(lines).split())
    start = f"auxiliary discovery {winner} congruence={contexts} {{ shape := {{ head := `{head},"
    body, sep, rest = text.partition("constructor and rewrite trace ")
    need(sep and body.startswith(start) and len(body) > len(start) and
         body.count("auxiliary discovery ") == 1 and " = " in body, "auxiliary method or goal")
    printed, sep, rest = rest.partition(" discarded ")
    need(sep and printed.replace(" ", "") == "[" + ",".join(trace.split()) + "]", "rewrite path")
    failed, sep, rest = rest.partition(" unused successes ")
    # The suffix of each rejection is the open, pretty-printed equality.
    # It can contain tuples, commas, brackets and generated binder names.
    got = re.findall(r"(?:^#?\[|\), )\((\d+), normal forms differ ", failed)
    labels = re.findall(r"(?:^#?\[|\), )\((\d+), ", failed)
    need(sep and labels == got == [str(i) for i in discarded] and failed.endswith(")]") and
         failed.count("normal forms differ ") == len(discarded), "discarded candidates")
    tail = re.fullmatch(r"#?\[(\d*)\] limits \{ conjectures := 24, rewrites := 64, depth := 5 \} "
                        r"cut=none raw heartbeats ([1-9]\d*)", rest)
    need(tail and tail[1] == "".join(map(str, unused)), "unused candidates or cutoff")
    need(int(tail[2]) <= 2_000_000_000, "helper heartbeat limit")
    same(cov.digest(text.rsplit(" raw heartbeats ", 1)[0].encode()),
         AUXILIARY[site], "helper terms and exclusions")
    return dict(winner=winner, congruence=contexts, discarded=discarded, unused=unused,
                trace=trace.split(), rawHeartbeats=int(tail[2]), diagnostic=key(lines))


def marker(slot, lines):
    ep = endpoints(slot)
    arm = slot["arm"]
    need(not any(re.search(r"warning:|error:|panic|sorry|unsolved goals", x, re.I) for x in lines),
         "unclassified diagnostics")
    full = "propext, Classical.choice, Quot.sound"
    expected = [(ep["operation"], full), (ep["link"], full)]
    if law := law_name(slot):
        expected.insert(0, (law, full if slot["case"] in {"reverse","checksum"} else "propext"))
    same(lines[-len(expected):], [f"'{r}' depends on axioms: [{a}]" for r,a in expected],
         "assumption reports")
    lines = lines[:-len(expected)]
    response = None
    if n.NUMERIC[numeric(arm)][0]:
        need(lines, "missing numeric diagnostic")
        response = json.loads(lines[-1])
        fields(response, "root residuals")
        same(lines[-1], json.dumps(response, ensure_ascii=False, separators=(",", ":")), "compact diagnostic")
        owner = PREFIX+"InferWipe.Returned.checked" if returned(slot) else ep["operation"]
        same(response["root"], owner, "residual owner")
        tasks = response["residuals"]
        need(type(tasks) is list and all(type(x) is str for x in tasks), "residual types")
        same([" ".join(x.split()) for x in tasks], goals(slot), "omission targets")
        lines = lines[:-1]
    helper = auxiliary(slot["case"], lines) if arm == "with-lemma" else None
    need(helper or not lines, "unexpected measured diagnostics")
    return dict(numeric=response, helper=helper)


def check_report(module, lines):
    """Reports on both projected frame proofs and the final audit."""
    names = {AUDIT: "", "LinkedCells": "touches frame outsidePair aliasedCell underpaid",
             "LinkedResult": "exactResult wrongGeneration overlap"}
    expected = [f"'Theseus.Tests.InferWipe.Returned.{r}' depends on axioms: "
                "[propext, Classical.choice, Quot.sound]" for r in names[module].split()]
    same(lines, expected, "linked reports " + module)


# The public header and the visibility-only copy use the same logical name
# and different source hashes. They must never share a native input map.
SUM_STAGES = ("write-"+links.CHECKSUM, "read-"+links.CHECKSUM)
SUM_FILE = links.CHECKSUM + ".lean"


def overlay_files(slot):
    if slot["case"] != "checksum":
        return []
    return [SUM_FILE, "client", *(t+"."+s for t in SUM_STAGES for s in ("json","log"))]


def overlay(folder, create=False):
    base = folder/"client"
    data = links.checksum_overlay()
    if create:
        base.mkdir(mode=0o700)
        for f, content in data.items():
            dest = base/f
            dest.parent.mkdir(parents=True,exist_ok=True)
            with dest.open("xb") as handle:
                handle.write(content)
    replay.exact_dir(base, list(data))
    for f,content in data.items():
        path = base/f
        need(path.stat().st_nlink == 1 and path.read_bytes() == content, "checksum overlay changed " + f)
    return {p: cov.digest(content) for p,content in data.items()}


def steps(folder, ctx):
    for step in n.steps(folder, ctx):
        if step["name"] == "compile-"+links.CHECKSUM:
            unit = links.checksum_unit()
            same(ctx["case"]["overlay"], unit, "checksum caller command")
            output = str(folder/SUM_FILE)
            same(step["argv"][-1], output, "checksum program consumed by Lean")
            args = [ctx["system"]["tools"]["importer"]["path"], "import", unit["files"][0], output,
                    "--name", unit["definition"], *unit["flags"]]
            for tag in SUM_STAGES:
                yield dict(name=tag, argv=args+["--write"] if tag==SUM_STAGES[0] else args,
                           cwd=str(folder/"client"), env=step["env"], output=output)
        yield step


def stage_file(folder, tag, suffix):
    return folder/(tag+"."+suffix) if tag in SUM_STAGES else n.stage_file(folder, tag, suffix)


def stage_row(step, log, event, previous, end, after):
    row = n.stage_row(step, log, event, previous, end, after)
    if step["name"] in SUM_STAGES:
        row.update(cwd=step["cwd"], env=step["env"])
    return row


def check_import(folder, lines, actual):
    unit = links.checksum_unit()
    path = folder/SUM_FILE
    same(actual, links.CHECKSUM_NATIVE, "checksum executable translation")
    same(lines, [f"Checked {unit['files'][0]} as {unit['definition']} in {path}"], "checksum import receipt")
    replay.verify_native(unit, path, overlay(folder))


def partitions(case, texts, slot, costs):
    """Partition input tokens once. Archive totals cannot be added to active totals."""
    files = costs.pop("wholeFiles").copy()
    excluded = {f: files.pop(f) for f in archives(slot)}
    order = case["order"]
    split = order.index(MEASURED)
    parts = {}
    for title, names in [("support", sorted(set(case["graph"]) - set(order))),
                         ("prerequisite", order[:split]), ("controlSupport", order[split+1:])]:
        parts[title] = {case["graph"][m]["path"]:files.pop(case["graph"][m]["path"])
                        for m in names if m not in texts and m not in case["native"] and m != links.CHECKSUM}
    parts["nativeInputs"] = {f:files.pop(f) for f in list(files) if f.endswith((".cpp",".hpp"))}
    costs["toolRoster"] = files
    costs["active"] = parts
    costs["archiveOnly"] = excluded
    return costs


def summarize(rows, start, end):
    report = n.summarize(rows, start, end)
    # The order is a verified postorder rooted at NumericCheck. Preserve
    # n.summarize's wall and all individual event costs, partition only
    # the otherwise ambiguous prerequisite bucket.
    stages = report["stages"]
    before = True
    stages.pop("prerequisite", None)
    for tag, ev in rows:
        if tag == "compile-"+MEASURED:
            before = False
        elif tag.startswith("compile-") and tag != "compile-"+AUDIT:
            part = "prerequisite" if before else "controlSupport"
            cur = stages.setdefault(part, dict(commands=0, wallNs=0, userUs=0, systemUs=0, peakKiB=0))
            cur["commands"] += 1
            cur["wallNs"] += ev["endNs"] - ev["startNs"]
            for field in ("userUs", "systemUs"):
                cur[field] += ev[field]
            cur["peakKiB"] = max(cur["peakKiB"], ev["peakKiB"])
    same(sum(x["commands"] for x in stages.values()), len(rows), "unpriced stage")
    same(sum(x["wallNs"] for x in stages.values())+report["otherNs"], end-start, "stage accounting")
    return report


# The event protocol below tracks b1_infer.record/produce/check, with
# distinct report validation, source partitions and proof roles. A common
# runner could take these hooks as private parameters after integration.
def record(folder, ctx, texts, slot, job, pin, start, end, events):
    """Reconstruct from live files. Never use a retained plan as the recipe."""
    need(type(pin) is str and re.fullmatch("[a-f0-9]{64}", pin), "review pin")
    need(intval(start, 1) < intval(end, 1) and type(events) is list, "job clock")
    for m,text in texts.items():
        need((folder/(m+".lean")).read_bytes() == text.encode(), "generated input drift")
    trial = folder/"trial"
    rows, prior = [], start
    for step, ev in zip(steps(folder, ctx), events, strict=True):
        tag, output = step["name"], step["output"]
        log = stage_file(folder, tag, "log")
        actual = digest(Path(output)) if output else None
        if tag in SUM_STAGES:
            check_import(folder, log.read_text().splitlines(), actual)
        if tag in ("write-"+links.SCAN, "read-"+links.SCAN):
            same(actual, links.SCAN_NATIVE, "signed four-element executable translation")
        if tag in ("write-"+links.STRIDE, "read-"+links.STRIDE):
            same(actual, links.STRIDE_NATIVE, "stride executable translation")
        if tag in ("write-"+links.SERIES, "read-"+links.SERIES):
            same(actual, links.SERIES_NATIVE, "series executable translation")
        saved = stage_row(step, log, ev, prior, end, actual)
        same(replay.read(stage_file(folder,tag,"json")), saved, "child receipt " + tag)
        if tag == "compile-" + MEASURED:
            same([step["argv"],step["env"]], [job["argv"],job["env"]], "anchor")
            observed = marker(slot, log.read_text().splitlines())
        if tag.startswith("compile-") and tag[8:] in texts and tag[8:] != MEASURED:
            check_report(tag[8:], log.read_text().splitlines())
        if tag == "fresh-input":
            same(log.read_text().splitlines(), ["replaying NumericInput with --fresh"], "fresh application")
        rows.append((tag,ev))
        prior = ev["endNs"]
    inspected = replay.verify(trial, ctx["case"], ctx)
    same(inspected["checked"], ctx["case"]["order"], "kernel scope")
    need(inspected["fresh"] is True and MEASURED in inspected["checked"], "lost input replay")
    # Seal the whole retained tree as well as command receipts, including generated source.
    manifest = {}
    for p in sorted(folder.rglob("*")):
        need(not p.is_symlink(), "indirect artifact")
        if p == folder/"receipt.json" or p.is_dir():
            continue
        need(p.is_file() and p.stat().st_nlink == 1, "aliased or special artifact")
        manifest[str(p.relative_to(folder))] = digest(p)
    ep = endpoints(slot)
    same(list(ep), slot["replay"], "ordered proof roles")
    prices = partitions(ctx["case"], texts, slot, n.costs(ctx,folder,texts))
    if slot["case"] == "checksum":
        prices["translated"][links.CHECKSUM] = n.lex((folder/SUM_FILE).read_text(), ".lean")
        original = prices["active"]["nativeInputs"][links.INT_LIST]
        exposed = n.lex((folder/"client"/links.INT_LIST).read_text(), ".hpp")
        need(exposed > original, "unpriced access change")
        prices["visibilityAdded"] = exposed - original
    return dict(schema=SCHEMA, scope="linked-projection", review=pin, command=key(job), slot=slot,
                routedSource=origin(source(slot)), projections=ctx["generated"],
                context=key(ctx), sealed=manifest, inspected=key(inspected), startNs=start, endNs=end, events=events,
                elapsed=summarize(rows,start,end), prices=prices, endpoints=ep, observed=observed, missingRoles=[])


def produce(root, src, slot, job, pin, invoke, clock=time.monotonic_ns):
    """Call invoke(step, merged_binary_stream) once per stage. Retain every attempted folder."""
    start = clock()
    folder, texts, ctx = setup(root, src, slot, job)
    folder.mkdir(mode=0o700)
    trial = folder/"trial"
    trial.mkdir()
    (trial/"objects").mkdir()
    (trial/"translations").mkdir()
    events, pending = [], "preparation"
    try:
        for m,text in texts.items():
            with (folder/(m+".lean")).open("xb") as out:
                out.write(text.encode())
        if slot["case"] == "checksum":
            overlay(folder,create=True)
        replay.stage(trial/"objects", ctx["case"], ctx["pins"])
        replay.publish(trial/"environment.json", replay.env(trial/"objects",ctx["system"]))
        for step in steps(folder,ctx):
            tag, output = step["name"], step["output"]
            pending = tag
            log = stage_file(folder, tag, "log")
            before = None
            if output and tag.startswith("read-"):
                before = digest(Path(output))
            elif output:
                need(not os.path.lexists(output), "preexisting result " + tag)
            if tag in SUM_STAGES:
                overlay(folder)
            with log.open("xb") as out:
                left = clock()
                result = invoke(dict(step, limits=CAP.copy()), out)
                right = clock()
            events.append(dict(result, startNs=left, endNs=right))
            after = digest(Path(output)) if output else None
            if before:
                same(before, after, "native read-back")
            row = stage_row(step, log, events[-1], start if len(events)==1 else events[-2]["endNs"], right, after)
            replay.publish(stage_file(folder,tag,"json"), row)
            if tag in SUM_STAGES:
                check_import(folder, log.read_text().splitlines(), after)
            if tag == "support":
                replay.verify_support(log.read_text().splitlines(),ctx["case"],trial,ctx["pins"])
        pending = "inspection"
        end = clock()
        data = record(folder,ctx,texts,slot,job,pin,start,end,events)
        same(setup(root,src,slot,job)[2], ctx, "inputs changed during operation")
        replay.publish(folder/"receipt.json", data)
    except BaseException as error:
        replay.publish(folder/"failed.json", dict(pending=pending, error=type(error).__name__,
                                                  startNs=start, endNs=clock(), events=events))
        raise
    return dict(command=key(job), startNs=start, endNs=end, exit=0, sha256=digest(folder/"receipt.json"))


def check(root, src, slot, job, pin, before):
    """The supervisor authenticates the stamp independently, including the job's interval."""
    folder, texts, ctx = setup(root, src, slot, job)
    fields(before, "command startNs endNs exit sha256")
    same([before["command"], before["exit"]], [key(job),0], "slot stamp")
    same(sorted(p.name for p in folder.iterdir()),
         sorted(["trial","receipt.json","fresh-input.json","fresh-input.log",
                 *overlay_files(slot),*(m+".lean" for m in texts)]),
         "unexpected files")
    path = folder/"receipt.json"
    need(folder.resolve() == folder and path.stat().st_nlink == 1, "indirect or aliased job")
    data = cov.read(path,before["sha256"])
    summary = record(folder,ctx,texts,slot,job,pin,before["startNs"],before["endNs"],data["events"])
    same(data,summary,"linked receipt")
    same(digest(path),before["sha256"],"unstable receipt")
    return dict(status="linked-projection", acceptance=False, newBodyCredits=0, observation=before["sha256"],
                **{f:summary[f] for f in ("slot","elapsed","prices","endpoints","observed",
                                          "routedSource","projections","missingRoles")})
