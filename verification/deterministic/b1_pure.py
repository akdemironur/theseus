"""Exact public comparison of native leaves, directed dispatch and checked traces."""
from pathlib import Path
import json
import re
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import b1_projection as p
from b1_projection import ROOT, BASE, n, need, same, digest

SELF = BASE+"b1_pure.py"
DIR = "tests/framework/pure/"
FIXED, DIRECTED, CERT = "fixed-simp-omega-grind directed certified".split()
ARMS = [FIXED,DIRECTED,CERT]
SITES = ["queue","reverse","next-code","offset","checksum"]
MEASURED, CONTROL, AUDIT = "PureInput PureReject PureAudit".split()
NS = "Theseus.Tests."
FW = "Theseus.Framework."
PINS = {
    "tests/framework/pure/Certified.lean": "65a610db8daccd9600b2e131fa5b49de8192cd01801ebe9034ecf0e89aeb1888",
    "tests/framework/pure/ChecksumCertificate.lean": "55b4b02bb57782f619a40d170c2862e9fc495ca8536c89dc5d12bb504bcb48a5",
    "tests/framework/pure/ChecksumControls.lean": "2e496e459c5f9d1cef05aa5dd020407bc6d1e9999700ecafda2bd506a62491e7",
    "tests/framework/pure/DispatchChecksum.lean": "89c96963026e74c0a099c0d61d6fcb984f6092c8e692822afd5bbe31d72f4f07",
    "tests/framework/pure/DispatchControls.lean": "9b1cd6624321d2c16e2ab9d817bae3f401f698aae068e4f88fe1b316cdb39847",
    "tests/framework/pure/DispatchIntegral.lean": "38bb07f7630d20f54f24e5beadfa8897b0de825bef7f8b4df9c842bcd76e0045",
    "tests/framework/pure/DispatchSites.lean": "95da34e8d29c7c9287600c54327758458184ff1a681abc54597cd70d7e0d8780",
    "tests/framework/pure/Native.lean": "290253055a3e0d79c956c1a5ee874fe6020ef80ca1d2468937c71f48892e4015",
    "tests/framework/pure/Replay.lean": "fc7829e50238022b5fed332e551d5c15463124fbef849a32938bf8293e5df15e",
    "tests/framework/pure/SaturateDirected.lean": "56121a4eb91d5c25f3f52e232972a5d9cb861eceaec42aa97f17f86f091080f7",
    "tests/framework/pure/SaturateReplay.lean": "99fb1a6af59fe716d391b36f41f2d8f9b9aa07b7eb3078f1bc364dadb507d859",
    "tests/framework/pure/SaturateSites.lean": "abf0c5a7aec0049972475ed845b83bc99e5a22df205e3f0ba093f11964ca672e",
    "tests/framework/pure/Sites.lean": "91d1d2b482975ce0736bbb342cb0ffd0bc2ba0fef21060c251a6c0e8db434837",
    "Theseus/Framework/Dispatch.lean": "8aeb0e95bf081a9971896d37e378b7629c7142d36ed0cb16561f778e4f07e01e",
    "Theseus/Framework/DispatchMode.lean": "d6856331d1c1eace03576d40b12496625909c785628738e63665090777313bca",
    "Theseus/Framework/Integral.lean": "2d21feaaba40571feb885d6f93a9e6cc61f34dde7b13db9ba456d0483af631b5",
    "Theseus/Framework/IntegralRead.lean": "a6397ad95056f1c8ff7e5a6c0bf5225371dde494fddf75fb4c6b3520f5e53d17",
    "Theseus/Framework/Pure.lean": "e7099d7287253d9b4d433099a0114e996a522efa4aca6c49f898ceeea529a3a8",
    "Theseus/Framework/Recurrence.lean": "d8e227dd4b187efc59bba60a7cdc0970a6caecf44ced28e74505dd0852550288",
    "Theseus/Framework/Saturate.lean": "2714152204cdf6179dbbd944d30aba33fb9338b9f97ba4b0587cea87baf58345",
    "tests/framework/AuditModules.lean": "2c5c977158c99b78c82f1d2cc48ad0e83f35af8a19ecd3a6b7b01e4fd7edfb95",
    "tests/framework/KernelDeps.lean": "2126b4370cf28df9d644611e99b190fb9250b6c81287a93a24c0bc2894d912f5",
}
TRANSLATIONS = {
    "Integral.Increment": ["conversion.hpp"],
    "Integral.IncrementProgram": ["conversion.cpp","conversion.hpp"],
    "Integral.Adjustment": ["conversion_method.hpp"],
    "Integral.AdjustmentProgram": ["conversion_method.cpp","conversion_method.hpp"],
    "Queue.Library": ["queue.hpp"],
    "IntList.Library": ["int_list.hpp"],
}


def code(module, *spans):
    path = DIR+module+".lean"
    text = (ROOT/path).read_bytes()
    same(n.cov.digest(text),PINS[path],"projection origin "+path)
    lines = text.decode().splitlines(True)
    return "".join("".join(lines[a-1:b]) for a,b in spans)


def mode(slot):
    return slot["case"], ARMS.index(slot["arm"])


def namespace(site, i):
    if site=="checksum":
        return ["FixedChecksum","DispatchChecksum","ChecksumCertificate"][i]
    if site=="reverse":
        return ["Islands.Directed","Dispatched","Islands.Replay"][i]
    if site=="queue" and i==1:
        return "Dispatched"
    return "PureSites."+["Native" if site=="queue" else "Fixed","Dispatched","Certified"][i]


def roots(slot):
    site,i = mode(slot)
    owner = NS+namespace(site,i)+"."
    trace = NS+"PureSites.Trace."
    if site=="queue":
        return [owner+"bound",owner+"bounds",trace+"queueBound"][i],NS+"PureSites.indexVC",owner+"queueSpec"
    if site=="reverse":
        return owner+"progress",NS+"Islands.Reverse.stitchReady",owner+("reverseVC" if i==1 else "reverse")
    if site=="checksum":
        return owner+"safe",owner+("premises" if i==2 else "formula"),owner+"executed"
    ref = site=="next-code"
    arithmetic = [trace+"next"] if ref else [trace+"offset",trace+"stepSafe"]
    return (arithmetic if i==2 else [FW+"Integral.Width.prove"],
            owner+("advance" if ref else "adjust"),owner+("referenceSpec" if ref else "methodSpec"))


def reports_for(names):
    return "\n"+"".join("#print axioms "+name+"\n" for name in names)


def only(names):
    return [n for obj in names for n in (obj if type(obj) is list else [obj])]


def fixed_integral(body, ref):
    """Fix the cast and range rules before elaboration. No dispatcher or cpp_verify."""
    h = "valid" if ref else "fits"
    hole = "cpp_pure ["+h+"]"
    same(body.count(hole),1 if ref else 3,"cast premises")
    simp = "simp (config := {maxSteps := 64}) only "
    bound = simp+"[Width.Representable,Fits] at "+h+" ⊢"
    rem = simp+"[Width.image,Width.modulus,Width.result,Fits] at "+h+" ⊢"
    finish = "first | omega | (split <;> omega)"
    pad = "\n"+("    " if ref else "      ")
    cast = pad+pad.join(["apply Width.prove","· "+bound,"  "+finish,"· "+rem,"  "+finish])
    body = body.replace("import Theseus.Framework.DispatchMode\n","").replace(
        "PureSites.Dispatched","PureSites.Fixed").replace(" "+hole,cast,1)
    if not ref:
        body = body.replace(hole,"("+bound+"; omega)",1)
        body = body.replace(hole,"("+simp+"[Width.Safe,Fits] at fits ⊢; omega)",1)
    return body


def fixed_checksum(body):
    """One literal native rule per dispatched leaf, on the same typed goals."""
    actions = iter(["exact Recurrence.Pair.normalize _ _","omega",
                    "grind (instances := 8) (branches := 8) (gen := 2) only",
                    "(apply Int.mul_le_mul <;> omega)", "(apply Int.mul_nonneg <;> omega)",
                    "omega","omega"]+["(unfold Fits; omega)"]*5)
    body = body.replace("Theseus.Framework.DispatchMode","Theseus.Framework.Recurrence")
    body = re.sub(r"cpp_pure \[[^]]*\]",lambda _:next(actions),body)
    same(list(actions),[],"checksum residuals")
    return body.replace("DispatchChecksum","FixedChecksum")


def application(slot):
    site,i = mode(slot)
    if site=="checksum":
        if i==2:
            body = code("ChecksumCertificate",(1,93))
        else:
            body = code("DispatchChecksum",(1,61),(64,64))
            if i==0:
                body = fixed_checksum(body)
    elif site=="reverse":
        if i==0:
            body = code("SaturateDirected",(1,5),(11,15),(23,32))
        elif i==1:
            body = code("DispatchSites",(1,2),(9,11),(82,114))
        else:
            body = code("SaturateReplay",(1,7),(10,11),(17,21),(25,27),(35,44))
    elif i==2:
        cut = {"queue":[(9,37)],"next-code":[(59,83)],"offset":[(38,58),(84,93)]}[site]
        op = {"queue":(73,78),"next-code":(11,31),"offset":(32,72)}[site]
        body = code("Certified",(1,1))+("" if site=="queue" else code("Certified",(3,3)))
        body += code("Replay",(1,8),*cut,(94,94))
        body += "\n"+code("Certified",(8,10),op,(79,79))
    elif site=="queue":
        body = (code("Native",(1,1),(6,8),(32,42)) if i==0
                else code("DispatchSites",(1,1))+code("Native",(1,1))+
                code("DispatchSites",(9,11),(22,33),(114,114)).replace("PureSites Islands","PureSites"))
    else:
        ref = site=="next-code"
        body = code("DispatchIntegral",(1,10),(11,33) if ref else (34,75),(76,76))
        if i==0:
            body = fixed_integral(body,ref)
    return body+reports_for(only(roots(slot)))


# Fixed interfaces. Neither proof terms nor the chosen arm enter the comparison type.
GOALS = {
    "queue": """open PureSites Library.Queue Library.Circular
abbrev Expected : Prop := ∀ {p : Program} {s : Site} {m : Memory} {q : Buffer Int}
    {n : Nat} {xs : List Int}, Header.Linked library p → Inside m s q →
    Represents q n xs → n ≤ 1073741824 → QueueVC p m q
""",
    "reverse": """open Islands Library.IntList
abbrev Expected : Prop := ∀ {p : Program} {m : Memory} {s : Library.IntList.Site} {node : Node}
    {todo done all : List Node} {holes : Nat}, Header.Linked Library.IntList.library p →
    Turn m s (node::todo) done → m.blocks.size + 2 + holes < 2^31 →
    (node::todo).reverse ++ done = all.reverse → Reverse.VC p m s node todo done all holes
""",
    "next-code": """open Framework PureSites Library.Integral
abbrev Expected : Prop := ∀ {x : Int}, Fits x →
  RefSpec incrementProgram "next_code" x
    (if x = 2147483647 then -2147483648 else x+1)
    (if x = 2147483647 then -2147483648 else x+1)
""",
    "offset": """open Framework PureSites Library.Integral
abbrev Expected : Prop := ∀ (c : Projection) (a : Addr) (g : Nat) {x n : Int}, Fits (n-x) →
  Output (operation.link methodLink) (amount.link methodLink) c a g x n (n-x)
    (if n-x = -1 then 0 else 1)
""",
    "checksum": """open Framework Framework.VC Framework.Recurrence Logic.Indexed RecurrenceSource
def declaration := cpp_select% (select program_declarations (.free "reverse_checksum")
  (some "int (IntListNode *&) noexcept") (some "_Z16reverse_checksumRP11IntListNode"))
def site := cpp_select% (loopSite declaration 3)
def change := cpp_select% (generate site.statement)
def zero : Point := ⟨0,0⟩
abbrev Expected : Prop := ∀ {k : Nat} {u : Point} {slots : Slots} {m : Memory},
    change.pair.Closed zero k u → k < 65535 → slots.Live change.pair u m →
    site.statement = change.loop ∧ ∃ out,
      slots.Effect program change.pair change.pair.code u (change.pair.step u) m out ∧
      change.pair.Closed zero (k+1) (change.pair.step u)
"""}


def challenges(slot):
    site = slot["case"]
    names = {"proof:false-bound":"DispatchControls.falseBound"}
    if site=="queue":
        names.update({"proof:zero-capacity":"DispatchControls.capacity","proof:wrong-wrap":"DispatchControls.wrongWrap"})
    if site=="offset":
        names["proof:unsafe-cast"] = "DispatchControls.wrongSignedCast"
    if site=="checksum":
        names["proof:overflow"] = "Boundary.overflow"
    names.update({"audit:unlicensed-theorem":"Boundary.forwarded","audit:wrong-instance":"Boundary.wrong"})
    return {k:NS+v for k,v in names.items()}


def rejection(slot):
    site = slot["case"]
    # Audit the same quantified type, including the reference/method receiver and inputs.
    body = "import PureInput\nimport Theseus.Framework.DispatchMode\n\n"
    extra = {"queue":[(42,50)],"offset":[(56,62)],"checksum":[(63,67)]}.get(site,[])
    body += code("DispatchControls",(5,7),(16,27),(51,55),*extra,(75,75))
    body += "\nnamespace Theseus.Tests.Boundary\nopen Logic\n"+GOALS[site]
    if site=="checksum":
        body += "\n"+code("ChecksumControls",(57,74))
    body += f"""
theorem exactCut : Expected := @{roots(slot)[2]}

class Choice where
  proof : Expected

opaque forwarded : Expected := @exactCut
local instance wrong : Choice := ⟨@forwarded⟩
theorem inferred [Choice] : Expected := @Choice.proof ‹Choice›
theorem replaced : Expected := inferred
end Theseus.Tests.Boundary
"""
    return body+reports_for([NS+"Boundary.exactCut",NS+"Boundary.replaced",
                             NS+"DispatchControls.noGlobal",NS+"DispatchControls.changedOperator"]+
                            [n for k,n in challenges(slot).items() if k.startswith("proof:")])


def requirements(slot):
    """Use original source bridges and check operation-to-law edges through opaque bodies."""
    site,i = mode(slot)
    owner = namespace(site,i)+"."
    required = only(roots(slot))[:-1]
    if site=="queue":
        required += ["PureSites."+x for x in ("queue","tail","nextHead")]
        required += ["Library.Queue.Source.push_def","Library.Queue.Source.pop_def"]
        if i==2:
            required += ["PureSites.Trace.signedProof","PureSites.Trace.turnProof","Framework.Pure.Linear.replay"]
    elif site=="reverse":
        required += ["Library.IntList."+x for x in ("reverse_step","Source.reverse_def","Turn.step","Turn.finish")]
        if i==1:
            required += [owner+"reverse"]+["Framework.Dispatch."+x for x in ("turn","exchange","permutation","independent")]
        else:
            required += ["Islands.Reverse.checked","List.reverse_perm"]
            if i==2:
                required += [owner+"turnPath","Framework.Saturate.Proof.replay","Framework.Saturate.rootSound"]
    elif site=="checksum":
        required += ["RecurrenceSource.program",owner+"linked","Int.mul_nonneg","Int.mul_le_mul"]
        required += ["Framework.Recurrence."+x for x in ("Bound.apply","Slots.execute","Slots.Live.tick",
                                                          "Slots.Live.add","Pair.preserve")]
        if i==2:
            required += [owner+x for x in ("productBounds","countFits","totalFits")]+["Framework.Pure.Linear.replay"]
        else:
            required += ["Framework.Recurrence.Pair.normalize"]
    else:
        required += ["Framework.Integral.Reader.binary"]
        if site=="next-code":
            required += ["PureSites.referenceLink","Library.Integral.incrementProgram","Framework.Write.spec"]
        else:
            required += ["PureSites.methodLink","Library.Integral.adjustmentProgram",
                         "Framework.Integral.Reader.truth","Framework.Output.prove"]
        if i==2:
            traces = ("regular","wrap") if site=="next-code" else ("subtract","minProof","maxProof")
            required += ["PureSites.Trace."+x for x in traces]+["Framework.Pure.Modular.replay"]
            if site=="offset":
                required += ["Framework.Pure.Linear.replay"]
    return required


def audit(slot):
    site,i = mode(slot)
    op = roots(slot)[2]
    blocked = ["Theseus.Applications",FW+"Pure.Hints",FW+"Saturate.Graph",FW+"Dispatch.kindOf",
               FW+"Dispatch.routes",NS+"DispatchControls",NS+"Boundary"]
    blocked.extend(NS+namespace(site,j) for j in range(3) if j!=i)
    if i!=2:
        blocked += [NS+"PureSites.Trace",FW+"Pure",FW+"Saturate"]
    if site=="reverse":
        blocked += ["Theseus.Library.IntList.reverse_progress","Theseus.Library.IntList.Turn.ready"]
    if site=="queue":
        blocked += ["Theseus.Library.Queue.Inside.tail","Theseus.Library.Queue.Inside.nextHead",
                    "Theseus.Library.Circular.Represents.push_arithmetic",
                    "Theseus.Library.Circular.Represents.pop_arithmetic"]
    bans = ",".join("`"+s for s in blocked)
    required = ",".join("``"+s for s in requirements(slot))
    ctrls = challenges(slot)
    checks = ",".join("``"+s for s in ctrls.values())
    return f"""import PureReject
import tests.framework.AuditModules

namespace Theseus.Tests.PureCheck
open Lean
set_option maxHeartbeats 12000000

run_meta do
  unless ← Meta.isDefEq (← getConstInfo ``{op}).type (mkConst ``Boundary.Expected) do
    throwError "changed operation cut"
  logInfo "matched {op}"

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let blocked := [{bans}]
  checkPass env [``{op}] blocked [{required}]
  checkModules env [`PureInput] blocked [``{op}]
  checkModules env [`PureReject] [] [{checks},``DispatchControls.changedOperator,``DispatchControls.noGlobal]
  checkPass env [``Boundary.exactCut] [``Boundary.wrong,``Boundary.forwarded] [``{op}]
  checkPass env [``Boundary.replaced] [] [``Boundary.wrong,``Boundary.forwarded,``{op}]
  for bad in [``Boundary.forwarded,``Boundary.wrong] do
    let refused ← try
      checkPass env [``Boundary.replaced] [bad] []
      pure false
    catch err =>
      unless (← err.toMessageData.toString).contains s!"depends on forbidden {{bad}}" do throw err
      pure true
    unless refused do throwError "unlicensed proof dependency"
    logInfo m!"rejected {{bad}}"

end Theseus.Tests.PureCheck
"""


def traces(slot):
    """(Owner, kind, number of explicit hypotheses, exact ordered attempt prefix)."""
    site,i = mode(slot)
    if i!=1:
        return []
    data = {
        "queue":[("bounds","arithmetic",3,"linear"),("bounds","arithmetic",2,"linear")],
        "reverse":[("progress","list",0,"list"),("reverse","split",2,"disjoint"),
                   ("reverse","permutation",0,"permutation"),("reverse","region",0,"union")],
        "next-code":[("advance","conversion",1,"cast")],
        "offset":[("adjust","conversion",1,"cast"),("adjust","signed",1,"range"),("adjust","signed",1,"range")],
        "checksum":[("shifted","recurrence",0,"recurrence"),("formula","integer",1,"linear"),
                    ("formula","integer",1,"linear nonnegative product polynomial"),
                    ("safe","integer",1,"linear nonnegative product"),("safe","integer",0,"linear nonnegative"),
                    ("safe","integer",2,"linear"),("safe","integer",2,"linear"),
                    *(("safe","signed",n,"range") for n in (2,2,0,2,4))]}
    return [(NS+namespace(site,i)+"."+decl,kind,n,attempts.split()) for decl,kind,n,attempts in data[site]]


def validate(raw, expected, names):
    # Lean asynchronous messages can arrive out of declaration order. Bind
    # the exact ordered attempts and multiplicity, including repeated leaves.
    leaves, reports = [], []
    for line in raw.splitlines():
        if line.startswith("pure "):
            obj = json.loads(line[5:])
            p.fields(obj,"declaration inputs kind nodes rank attempts")
            same(line[5:],json.dumps(obj,ensure_ascii=False,separators=(",",":")),"compact dispatcher trace")
            need(1<=p.intval(obj["nodes"])<=128 and type(obj["attempts"]) is list,"node/trace bound")
            leaves.append(obj)
        else:
            m = re.fullmatch(r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",line)
            need(m is not None,"unexpected pure output")
            axs = m[2].split(", ") if m[2] else []
            need(set(axs)<={"propext","Quot.sound","Classical.choice"} and
                 len(axs)==len(set(axs)),"unapproved assumption")
            reports.append([m[1],axs])
    same([entry[0] for entry in reports],names,"ordered reports")
    labels = [dict(declaration=owner,inputs=count,kind=FW+"Dispatch.Kind."+kind,rank=len(attempts),
                   attempts=[FW+"Dispatch.Route."+r for r in attempts]) for owner,kind,count,attempts in expected]
    actual = [{k:v for k,v in leaf.items() if k!="nodes"} for leaf in leaves]
    same(sorted(actual,key=p.key),sorted(labels,key=p.key),"dispatch owners, routes and multiplicities")
    return dict(traces=leaves,axioms=reports)


def tracked(case):
    """Bind the original included C++ files in the checked-in translation headers."""
    sources = set()
    for stem,ls in TRANSLATIONS.items():
        m = "Theseus.Library."+stem
        if m in case["graph"]:
            path = ROOT/case["graph"][m]["path"]
            files = ["examples/library/"+s for s in ls]
            actual = [line for line in path.read_text().splitlines() if line.startswith("-- ") and
                      " SHA256 " in line and not line.startswith("-- Declarations ")]
            same(actual,["-- "+f+" SHA256 "+digest(ROOT/f) for f in files],"native header "+m)
            sources.update(files)
    return sources


class Pure(p.Adapter):
    ROW = "pure"
    POLICY = "bed7678c51cd8c892cc10c078de9725b0f57aa12b9120055d22102e5e573e469"
    SELF, SITES, ARMS, MEASURED, AUDIT = SELF, SITES, ARMS, MEASURED, AUDIT

    def endpoints(self,slot):
        return dict(zip(["pure","law","operation"],roots(slot),strict=True))

    def controls(self,slot):
        return challenges(slot)

    def support(self):
        for f,h in PINS.items():
            same(digest(ROOT/f),h,"reviewed pure source "+f)
        return p.support("dispatch","checksum-linear","pure")

    def design(self,folder,slot,deps):
        texts = {MEASURED:application(slot),CONTROL:rejection(slot),AUDIT:audit(slot)}
        case = p.graph(folder,texts,deps,AUDIT)
        active = p.links.restrict(MEASURED,case["graph"],case["native"])
        positive = set(active["graph"])
        same(case["order"][:len(active["order"])],active["order"],"control preload")
        need(positive.isdisjoint({CONTROL,AUDIT,"RecurrenceCases",FW+"PureHints",FW+"SaturateGraph"}),
             "solution or producer in positive imports")
        need(not any(m.startswith("tests.framework.pure.") and m.rsplit(".",1)[1] not in {"Sites","SaturateSites"}
                     for m in case["graph"]),"original comparison visible")
        site,i = mode(slot)
        same(sorted(case["native"]),["RecurrenceSource"] if site=="checksum" else [],"native source")
        same(FW+"DispatchMode" in positive,i==1,"dispatcher visibility")
        same(FW+"Pure" in positive or FW+"Saturate" in positive,i==2,"certificate visibility")
        need(FW+"DispatchMode" in case["order"],"no negative trigger checks")
        same("tests.framework.pure.SaturateSites" in positive,site=="reverse","unselected operation input")
        return texts,case

    def inputs(self,case,slot,texts):
        return set(PINS)|tracked(case)

    def reports(self,case,slot,texts,logs):
        def names(m):
            return re.findall(r"^#print axioms (\S+)",texts[m],re.M)
        positive = validate(logs[MEASURED],traces(slot),names(MEASURED))
        tests = validate(logs[CONTROL],[(NS+"DispatchControls.noGlobal","arithmetic",0,["linear"])],names(CONTROL))
        same(names(MEASURED),only(roots(slot)),"proof reports")
        same(logs[AUDIT].splitlines(),["matched "+roots(slot)[2],"rejected "+NS+"Boundary.forwarded",
                                       "rejected "+NS+"Boundary.wrong"],"type and rejection checks")
        return dict(positive=positive,controls=tests,checks=logs[AUDIT].splitlines(),
                    attempts=sum(len(t["attempts"]) for t in positive["traces"]))

    def prices(self,case,slot,texts,raw):
        bill = p.partition(case,texts,MEASURED,raw,PINS,tracked(case))
        body = texts[MEASURED]
        site,i = mode(slot)
        # Textual evidence. Do not count an invocation or a named dependency
        # as the underlying kernel proof size or as an executed rewrite count.
        replays = {k:body.count(k) for k in ("Linear.replay","Modular.replay","Proof.replay")}
        expected = {"queue":[2,0,0],"reverse":[0,0,1],"next-code":[0,2,0],"offset":[2,1,0],"checksum":[4,0,0]}
        same(list(replays.values()),expected[site] if i==2 else [0]*3,"literal replay sites")
        # Price the selected statement separately from upstream proofs, imports
        # and audit commands, without trying to split a mixed proof line.
        header, operation = body.split("\ntheorem "+roots(slot)[2].rsplit(".",1)[1]+" ",1)
        proof, prints = operation.split("#print axioms ",1)
        parts = [header,"theorem "+roots(slot)[2].rsplit(".",1)[1]+" "+proof,"#print axioms "+prints]
        cuts = dict(zip(["preludeAndLaws","operationAndClose","reports"],
                        [n.lex(text,".lean") for text in parts],strict=True))
        same(sum(cuts.values()),bill["tokens"]["application"],"application cuts")
        bill["applicationSplit"] = cuts
        bill["evidence"] = {
            "theorem-sets":requirements(slot),
            "triggers":["Theseus.Framework.Dispatch.supportCons"] if i==1 and site=="reverse" else [],
            "rewrites":{"sourceCommands":re.findall(r"(?<!\w)(?:rw|simp|grind|omega|cpp_pure)(?!\w)",
                                                n.meter.strip_comments(body,".lean")),
                        "dispatchRules":[rs for _,_,_,rs in traces(slot)]},
            "trace-reconstruction":replays}
        return bill


runner = Pure()
project, sources = runner.project, runner.sources
bind, approved = runner.bind, runner.approved
produce, check = runner.produce, runner.check
