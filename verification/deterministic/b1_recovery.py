"""Compare open public recovery clients before installing providers or witnesses."""
from pathlib import Path
import re
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import b1_projection as p
import b1_cleanup as life
import b1_loop_cleanup as loop
from b1_projection import ROOT, BASE, n, need, same, digest
from b1_cleanup import GR, MINI, RC, RESTORE, names, prints, read_prints, substitute

SELF = BASE+"b1_recovery.py"
SITES = ["growth","recover","placement","unique"]
ARMS = ["explicit","public"]
MEASURED, LINK, REVIEW, AUDIT = "RecoveryInput RecoveryLink RecoveryReview RecoveryAudit".split()
REC = "tests/framework/recovery/"
LT = "tests/framework/lifetime/"
MINI_RULES = "Theseus/Library/Mini/ClientRules.lean"
ORDER = "Theseus/Applications/RecoverTrace.lean"
CHECK = "Theseus/Applications/RecoverOpen.lean"
RENEW = "Theseus.Tests.Renew."
REPLACE = "Theseus.Tests.Replacement."
U = "Theseus.Library.Unique."
FLAT = "RenewCancel RenewFailure RenewRecover ReplacementSpan ReplacementExit ReplacementClient".split()
NATIVE = dict(definition=RENEW+"program",files=["tests/framework/renew.cpp"],flags=[])
UNITS = {U+"Library":["unique_int.hpp"],U+"ProgramA":["unique_a.cpp","unique_int.hpp"],
         U+"ProgramB":["unique_b.cpp","unique_int.hpp"]}
WITNESSES = {MINI+"Witness","Theseus.Applications.RecoverWitness",U+"Witness"}

PINS = {
    "tests/framework/recovery/RenewCancel.lean":"6272b30c7102f743d4c31c0b7b05cd4d494ec3baf9a35e1bf5ff82aebc46c348",
    "tests/framework/recovery/RenewFailure.lean":"0b4f4baa667eb65266b1d1e8008caeaf9ac3a7c6c7d25db1178809f3a57ba4d3",
    "tests/framework/recovery/RenewRecover.lean":"9c9c905efdacb6aac93a773d9c9d6c3832200ce3ada0c148402ae579c5eb38dd",
    "tests/framework/recovery/RenewClient.lean":"cdbdba3add627210d5cd803b0ca7a30d4b8aa5801962ddee37a266663488e084",
    "tests/framework/recovery/RenewLink.lean":"f507970d826b24d7aa8e9672b6db0a4a1bf9ff0a082977badd066e091995467f",
    "tests/framework/recovery/RenewControls.lean":"cd3961c13ac37a06afcf684bd1d8b9a1b65025807b93f4f1d405feda24b99446",
    "tests/framework/recovery/RenewAudit.lean":"df3c67af3ed92b1819ed448515ea3e073359297ce4cd49c245cfaef8a827e7dd",
    "tests/framework/recovery/ReplacementSpan.lean":"7b0e686150317e315ca1cc7b887dc723cc356c42fbf55d902279d33ba9ae3a08",
    "tests/framework/recovery/ReplacementExit.lean":"d654c00eab4f7cbf2d032a64e486c6c07d03d28f0cafa2cf79b2847fa4699e63",
    "tests/framework/recovery/ReplacementClient.lean":"e261752cad0e183956ada5b20f71bfabc55b62e244780777593c8420c6564080",
    "tests/framework/recovery/ReplacementMain.lean":"235e2660598bdca2a3c15caf5d241b226b16ab03d808a0edb73468c5ddd069c7",
    "tests/framework/recovery/ReplacementLink.lean":"14fe2a8c5623cbb01960a4ce1a54a884f9914afa7aede6e8dfa785c93eb9591a",
    "tests/framework/recovery/ReplacementControls.lean":"fac1b350c60fd81d56ca50e62ac522b9d1064ed20d3e937d0777f732aa9c19c7",
    "tests/framework/recovery/ReplacementAudit.lean":"23f45f0ab49df4f57128dd12e73973f14f9317e414f9853de80adf21db9b19ab",
    "tests/framework/lifetime/BoundaryLink.lean":"2103e7be7a0ccc00d3796f1e2f3eb7a5db0ddd5dc22b3bcae9b998d3a62ab45c",
    "tests/framework/lifetime/BoundaryRecovery.lean":"abb6765a3d385f4ce43c9e3d09e683029aa8b7ade62b4da360e978a18ee9c812",
    "tests/framework/lifetime/BoundaryControls.lean":"676c3f0d97e868ecbf9c14a7b4af1c9573d17d7f0181b8211e46e523ffa1241d",
    "tests/framework/lifetime/GrowthClient.lean":"f177759876cd8402b695a2db13693b8d93701d451dc49d6678b255942e471867",
    "tests/framework/lifetime/GrowthCases.lean":"210b2cd6389b0ed85653d971e80524510f8d2c55538cc46e7b99c32527e549d6",
    "tests/framework/lifetime/GrowthLink.lean":"461138949aee8bfcbed2c37361f07a31f3215671a6b9f94e61062d6c34372159",
    "tests/framework/lifetime/GrowthProvider.lean":"4db195febc337106a60698cc645544edbafea108825e8ebb0b371d5164b544d0",
    "tests/framework/lifetime/GrowthWitness.lean":"a2306b3c435724b9f33530bf2ebcd19e5cb5fa1856fc8aef214a340e2ee8905e",
    "tests/framework/lifetime/GrowthDeps.lean":"f39ce4eb8958b634751acbdd573432bd8da1224dacd614c828fb499e76332ab5",
    "Theseus/Library/Mini/ClientRules.lean":"e244a399cc285605e9df4f489baa0ea93ab8c9836ea9b6f3bfe782371ae9e820",
    "Theseus/Library/Mini/ClientSource.lean":"d9278043825c344adac8daab0b6e4ba9a6ca3c27f790ba82b56e8f0bb929c17b",
    "Theseus/Library/Mini/Witness.lean":"5d213a7346401f31cc03d3643d93602523913c3daba422ba2589c583f0f8716d",
    "Theseus/Applications/RecoverTrace.lean":"37c4ad5ae822bf6d104b8899d322d0a687bf567f86124e4f6b3679fc7916bce4",
    "Theseus/Applications/RecoverOpen.lean":"4a87e875bfe56fa0e7d6ba3f71c10c041494298c6dd903e0c977e0a6c0bc3bb9",
    "Theseus/Applications/RecoverWitness.lean":"2839d8c62b8a34f93836bae1b6cd1a891800f9ffcf5452ae5006c577eedac67a",
    "Theseus/Applications/Owner.lean":"2c73c0d53279c1114381ee634b83ae598963030d18547fdd0a5d8610d58a2923",
    "Theseus/Library/Unique/ProgramA.lean":"6e892a613451b30620f0dee8df1e19b4158fbf7c2d6ebfae6d7b39b8c7044e4d",
    "Theseus/Library/Unique/ProgramB.lean":"f8c4d7a040f2474c0a2d3ee44b10d1c7c15680c6287eaaa5362dea64cda3cae7",
    "Theseus/Library/Unique/Library.lean":"36d9a314e7adeea8864cba5d1720e43eac218809c885136bfa54eb6c3edd10a1",
    "Theseus/Library/Unique/Witness.lean":"ae3ea2e3b4ec60c934b32dbacd1d3d04dce2195ab13423b59e77e93fc194ef44",
    "Theseus/Library/Unique/ClientEntry.lean":"726d1cfc37a91905cad38b0d44bc57e76f17b9e5af6f4f3b1f83331d1af4a6e7",
    "Theseus/Applications/RestoreDispatch.lean":"a528f26ecb2451674ff3fbef7e3fab75bb29bff9a7f957f47d24b92f304a2207",
    "Theseus/Framework/Resumption.lean":"9eee101edb45c7913ec7b0e4d621156d726426af52aaf966bc757b2537ff9297",
    "Theseus/Framework/Renewal.lean":"dd08ca445e7e0b4a538a16e1de86ee36553d4b11e5de986d4fd1fb3d781545dd",
    "Theseus/Framework/LifetimeComposition.lean":"6f9eb8deecae5bafff9e2299cd720d7c2f82c06a94b6d366618ff3a93eda6519",
    "tests/framework/invoke/Check.lean":"4622f7435258d33d016fbebfec9b18bbe9f444476be51f0ed50f557d296552d3",
    "tests/framework/AuditParts.lean":"3f0e8db30ac4bdbf8bde23ac7e8c34742164ed971a6b37b1982ec9aa1e679e74",
    "tests/framework/AuditModules.lean":"2c5c977158c99b78c82f1d2cc48ad0e83f35af8a19ecd3a6b7b01e4fd7edfb95",
    "tests/framework/KernelDeps.lean":"2126b4370cf28df9d644611e99b190fb9250b6c81287a93a24c0bc2894d912f5",
    "tests/framework/renew.cpp":"ea1ad661e2382077a9b5acaa6aea4f383ae8651ca29488b04fb0ef43f54aa7ca",
    "verification/deterministic/b1_cleanup.py":"0c951d8a8c5c2f8ce193b10633c92a866f6f3e634e3b01b254343adbe671f837",
}


def mode(slot):
    need(slot["case"] in SITES and slot["arm"] in ARMS,"recovery selector")
    return slot["case"],slot["arm"]=="public"


def code(unit,*ranges):
    path = unit if "/" in unit else (LT if unit.startswith(("Growth","Boundary")) else REC)+unit+".lean"
    return loop.piece(path,PINS,*ranges)


def endpoints(slot):
    site,_ = mode(slot)
    names = {
        "growth":([GR+"runClient"],[GR+"closed"],[GR+"verified"],[MINI+"witness"]),
        "recover":([RESTORE+"checked",RESTORE+"publicMain"],[RC+"receipt"],
                   [RC+"main",RC+"observed"],[RESTORE+"onThrow",RESTORE+"onReturn"]),
        "placement":([RENEW+"client"],[RENEW+"directResult",RENEW+"composedResult"],
                     [RENEW+"verified",RENEW+"nativeWord"],[RENEW+"witness"]),
        "unique":([REPLACE+"client"],[REPLACE+"linked"],
                  [REPLACE+x for x in ("verified","allPaths","holes")],[U+"witnessB"])}
    return dict(zip(["client","link","adequacy","witness"],names[site],strict=True))


def controls(slot):
    site,_ = mode(slot)
    result = {"audit:private-cleanup":AUDIT+".privateCut"}
    if site=="placement":
        result["proof:stale-value-from-address"] = RENEW+"Failure.noStaleRead"
    if site=="unique":
        result["proof:lost-moved-owner"] = REPLACE+"noLoss"
    return result


def reports(slot):
    site,public = mode(slot)
    roots = endpoints(slot)
    if site=="growth":
        main = [] if public else [MINI+"Caller.explicitComplete"]
        link = [GR+"closed",GR+"verified"]
        controls = [GR+"exactAnswer",GR+"noEarly",GR+"noStrongBudget",GR+"noLostEntry",GR+"noSwappedWord"]
    elif site=="recover":
        main = [] if public else [RESTORE+"sample"]
        link = [RC+x for x in ("provider","linked","receipt","main","observed")]
        controls = ["BoundaryReplay.Controls."+x for x in ("recoveredExact","wrongRecoveryHistory")]
    elif site=="placement":
        main = [RENEW+x for x in ["issue","retire","endpoint",*(["bothOrders"] if public else []),
                                   "Result.verified","Result.walk"]]
        link = [RENEW+x for x in ("selected","entered","direct","fragment","composed",
                                   "directResult","composedResult","verified")]
        controls = [RENEW+x for x in ("exactResult","nativeWord","sameValueNewLifetime","retiredOwner",
                    "Failure.retained","Failure.noRollback","Failure.noStaleRead","Failure.exactRetry",
                    "Failure.wrongHistory")]
    else:
        main = [REPLACE+x for x in [*(["movements"] if public else []),
                                     "throwRead","Checked.receipt","Checked.observation"]]
        link = [REPLACE+x for x in ("checked","linked","complete","verified","allPaths","holes")]
        controls = [REPLACE+x for x in ("exactResult","reached","wrongReceipt","reordered","forgotten",
                    "staleGeneration","noHandler","assignment","noCopy","noLoss","actualCuts")]
    # Preserve the exact same reporting overhead in both open client files.
    # Extra helper proofs are reviewed only after installation.
    return {MEASURED:roots["client"],LINK:link,REVIEW:[*main,*roots["witness"],*controls]}


def growth(public):
    head = code("GrowthClient",(1,2))
    client = code("GrowthClient",(7,13))
    if not public:
        body = code(MINI_RULES,(7,12),(26,54))
        head += "\n"+substitute(body,("theorem complete ","theorem explicitComplete "))+"\n"
        client = substitute(client,("Caller.complete","Caller.explicitComplete"))
    return (head+"\n"+client,"import RecoveryInput\n"+code("GrowthLink",(2,10),(12,12)),
            "import RecoveryLink\nimport GrowthCases\n"+code("GrowthWitness",(2,15),(17,17)))


def recover(public):
    # The explicit caller discharges the two quantified postcondition cases.
    # The public caller applies the ordered rule directly at each fixed post.
    setup = code(CHECK,(1,6))
    safe = "theorem publicMain (api : AttemptAt recovered) : VerifiedMain recovered " \
           "(fun z => z = 38 ∨ z = 193) (fun _ => False) := "
    if public:
        setup += code(CHECK,(7,10))+safe+"by cpp_client\n"
    else:
        setup += code(ORDER,(7,11))+substitute(code(CHECK,(7,10)),
            ("by cpp_client","sample api (fun w o => w = [Logic.Guard.event] ∧ "
             "(o = .normal 38 ∨ o = .normal 193)) ⟨rfl,.inl rfl⟩ ⟨rfl,.inr rfl⟩"))
        setup += safe+"\n"+substitute(code("BoundaryLink",(43,44)),("sample linked","sample api"))
    setup += "\nend Theseus.Applications.Restoration\n"
    link = "import RecoveryInput\n"+code("BoundaryLink",(1,2),(6,41))+"""
theorem receipt :
    Resumption.Prove recovered (fun w o => w = [event] ∧ (o = .normal 38 ∨ o = .normal 193)) :=
  Applications.Restoration.checked linked

theorem main : VerifiedMain recovered (fun z => z = 38 ∨ z = 193) (fun _ => False) :=
  publicMain linked

"""+code("BoundaryLink",(46,48))+"  receipt.observed walk\n\nend BoundaryReplay.Recovery\n"
    review = """import RecoveryLink
import Theseus.RunTrace
import Theseus.Applications.RecoverWitness

namespace BoundaryReplay.Controls
open Theseus Logic RollbackTrace Library.Guard

"""+code("BoundaryControls",(33,41),(51,53))+"\nend BoundaryReplay.Controls\n"
    return setup,link,review


def placement(public):
    source = code("RenewClient",(1,156),(164,164))
    if not public:
        # Keep the exact published generation and both independent slot reads.
        body = substitute(code("RenewClient",(80,84)),(" fresh (by"," h (by"),(" other (by"," g (by"))
        local = "    have reads : Eval p answer after (.num 48) after := by\n" + \
                "".join("    "+line for line in body.splitlines(True))
        source = substitute(source,(code("RenewClient",(77,85)),""),
                            ("    have go : To p",local+"    have go : To p"),
                            ("Arguments.ret (bothOrders pub h g)","Arguments.ret reads"))
    # Both implementations are installed in both arms. Native input follows the open proof.
    link = "import RecoveryInput\n"+code("RenewLink",(1,1),(3,90),(99,99))
    review = "import RecoveryLink\nimport RecoveryReach\n"+code("RenewControls",(2,9),(14,88),(102,102))
    return source,link,review


def unique(public):
    source = code("ReplacementMain",(1,100),(106,106))
    if not public:
        movement = "  have path : "+code("ReplacementMain",(20,20)).lstrip()
        movement += "".join("  "+line for line in code("ReplacementMain",(21,22)).splitlines(True))
        source = substitute(source,(code("ReplacementMain",(19,23)),""),
                            ("  have phases := movements spec fx fy fz γ",movement+"  have phases := path γ"))
    return (source,"import RecoveryInput\n"+code("ReplacementLink",(2,42),(49,49)),
            "import RecoveryLink\n"+code("ReplacementControls",(2,79),(91,91)))


def design(slot):
    site,public = mode(slot)
    gen = dict(growth=growth,recover=recover,placement=placement,unique=unique)[site]
    texts = {key:text+"\n"+prints(roots) for (key,roots),text in zip(reports(slot).items(),gen(public),strict=True)}
    if site=="placement":
        reach = "import RenewProgram\n"+code("RenewControls",(3,5),(8,13),(102,102))
        texts = {MEASURED:texts[MEASURED],LINK:texts[LINK],"RecoveryReach":reach,REVIEW:texts[REVIEW]}
    return texts



def fixed(slot):
    site,_ = mode(slot)
    if site=="growth":
        return ("open Theseus Library.Mini",
                {GR+"runClient":"∀ {c : Caller.Views}, Caller.Spec program c → Caller.Complete program 42",
                 GR+"closed":"Caller.Complete program 42",
                 GR+"verified":"Logic.VerifiedMain program (· = 42) (fun _ => False)",
                 MINI+"witness":"OutcomeOf program (.normal 42)",
                 GR+"exactAnswer":"∀ o, OutcomeOf program o ↔ o = .normal 42"})
    if site=="recover":
        truth = "Resumption.Prove recovered (fun w o => w = [Logic.Guard.event] ∧ " \
                "(o = .normal 38 ∨ o = .normal 193))"
        safe = "VerifiedMain recovered (fun z => z = 38 ∨ z = 193) (fun _ => False)"
        return ("open Theseus Logic Framework Applications.Restoration Library.Guard",
                {RESTORE+"checked":"AttemptAt recovered → "+truth,
                 RESTORE+"publicMain":"AttemptAt recovered → "+safe,
                 RC+"receipt":truth,RC+"main":safe,
                 RC+"observed":"∀ {w r}, RollbackTrace.Walk recovered .all (initial recovered) w (.final r) → "
                               "w = [Logic.Guard.event] ∧ (r = .normal 38 ∨ r = .normal 193)",
                 RESTORE+"onThrow":"OutcomeOf recovered (.normal 38)",
                 RESTORE+"onReturn":"OutcomeOf recovered (.normal 193)",
                 "BoundaryReplay.Controls.recoveredExact":"∀ r, OutcomeOf recovered r ↔ "
                    "r = .normal 38 ∨ r = .normal 193"})
    if site=="placement":
        return ("open Theseus Logic Tests.Renew",
                {RENEW+"client":"∀ {p : Program} {d : Framework.Definition p} {s : Framework.PlacementSite d}, "
                    "Begin s → Contract s → (∀ γ, initialWorld γ (initial p) = world γ {}) → Result p",
                 RENEW+"directResult":"Result program",RENEW+"composedResult":"Result program",
                 RENEW+"verified":"VerifiedMain program (· = 48) (fun _ => False)",
                 RENEW+"witness":"OutcomeOf program (.normal 48)",
                 RENEW+"exactResult":"∀ o, OutcomeOf program o ↔ o = .normal 48",
                 RENEW+"Failure.noStaleRead":"∀ P T, ¬ VerifiedMain (Failure.source false) P T",
                 RENEW+"Failure.exactRetry":"∀ o, OutcomeOf (Failure.source true) o ↔ o = .normal 42"})
    return ("open Theseus Logic Tests.Replacement Library.Unique",
            {REPLACE+"client":"∀ {p : Program} {V : View} {x y z : Int}, Spec p V → Caller.EntryB p f x y z → "
                "Fits x → Fits y → Fits z → Checked p x y z",
             REPLACE+"checked":"Checked programB 10 20 22", REPLACE+"linked":"Receipt programB 20 word 42",
             REPLACE+"verified":"VerifiedMain programB (· = 20) (fun _ => False)",
             REPLACE+"allPaths":"∀ {v o}, RollbackTrace.Walk programB .all (initial programB) v (.final o) → "
                "o = .normal 20 ∧ v = [.entered ⟨⟨24,0⟩,0,dtorName⟩,.entered ⟨⟨4,0⟩,0,dtorName⟩,"
                ".entered ⟨⟨1,0⟩,0,dtorName⟩] ∧ ∃ mid, report 10 20 22 mid",
             U+"witnessB":"OutcomeOf programB (.normal 20)",
             REPLACE+"exactResult":"∀ o, OutcomeOf programB o ↔ o = .normal 20"})


def audit_growth(public):
    selected = "complete" if public else "explicitComplete"
    avoided = "explicitComplete" if public else "complete"
    output = code("GrowthDeps",(9,23),(27,37))
    output = substitute(output,("``Caller.complete","``Caller."+selected),
                        ("[``install,``GrowthReplay.execute","[`Theseus.Library.Mini.Caller."+avoided+
                         ",``install,``GrowthReplay.execute"))
    return output+"""  checkModules env [`RecoveryInput] ([``GrowthReplay.execute,``install,``Mini.implementation] ++ blocked)
    [``runClient]
  checkModules env [`RecoveryLink] blocked [``closed,``verified]
  checkModules env [`RecoveryReview] [] [``exactAnswer,``noEarly]
  checkPass env [``witness] [`GrowthReplay] [``program]

end GrowthReplay.Audit
"""


def audit_recover(public):
    ban = "[`Theseus.Applications.Restoration.sample]" if public else "[]"
    needed = "" if public else ",``sample"
    return f"""namespace BoundaryReplay.Audit
open Lean Theseus Tests Applications.Restoration Framework Framework.Resumption Framework.LifetimeBoundary

set_option maxHeartbeats 18000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let denied := [``onThrow,``onReturn,``initial_sound,``RollbackTrace.record_sound]
  let privateProof := [`BoundaryReplay.Recovery,`Theseus.Applications.Restoration.Header]
  checkModules env [`RecoveryInput] (denied ++ privateProof ++ {ban}) [``Applications.Restoration.checked,``publicMain]
  for root in [``Applications.Restoration.checked,``publicMain] do
    checkPass env [root] (denied ++ privateProof ++ {ban})
      [``applyAttempt,``AttemptAt,``beginMain,``Begin.increments,``Complete.ret{needed}]
  checkModules env [`RecoveryLink] denied [``Recovery.observed,``Recovery.main,``Recovery.provider]
  checkPass env [``Recovery.provider] (``Header.operation :: denied)
    [``Recovery.clean,``Recovery.schedule,``Recovery.first,``Recovery.second,``Plan.replay,
     ``Header.guardDispose,``Header.build,``Logic.Guard.consume_guard]
  checkPass env [``Recovery.observed] denied
    [``Recovery.provider,``Recovery.receipt,``Applications.Restoration.checked,``Prove.observed]
  checkPass env [``Recovery.main] denied [``Recovery.linked,``publicMain]
  checkPass env [``onThrow,``onReturn] (privateProof ++ [``Applications.Restoration.checked,``publicMain]) [``Library.Guard.recovered]
  checkModules env [`RecoveryReview] [] [``Controls.wrongRecoveryHistory,``Controls.recoveredExact]
  checkPass env [``Controls.recoveredExact] [] [``Recovery.observed,``onThrow,``onReturn]
end BoundaryReplay.Audit
"""


def audit_placement(public):
    review = code("RenewAudit",(6,42))
    review = substitute(review,("`RenewClient]","`RecoveryInput]"),("`RenewLink]","`RecoveryLink]"),
                        ("`RenewControls]","`RecoveryReview]"))
    if not public:
        review = substitute(review,("``bothOrders,","``Logic.Eval.add,"),
                            ("[``program,``entered,``direct","[`Theseus.Tests.Renew.bothOrders,``program,``entered,``direct"))
    return review


def audit_unique(public):
    review = substitute(code("ReplacementAudit",(4,38)),("`ReplacementMain]","`RecoveryInput]"),
                        ("`ReplacementLink]","`RecoveryLink]"),("`ReplacementControls]","`RecoveryReview]"))
    if not public:
        review = substitute(review,("``movements,",""),("let publicOnly := noWitness",
                            "let publicOnly := `Theseus.Tests.Replacement.movements :: noWitness"))
    return review


def markers(slot):
    return ["matched "+k for k in fixed(slot)[1]]+["checked private cut "+slot["case"]+" "+slot["arm"]]


def audit(slot):
    site,public = mode(slot)
    context,types = fixed(slot)
    header = """import RecoveryReview
import tests.framework.invoke.Check
import tests.framework.AuditParts

section
"""+context+"\n"+ "".join("#cpp_expect "+name+" : "+typ+"\n" for name,typ in types.items())+"end\n\n"
    body = dict(growth=audit_growth,recover=audit_recover,placement=audit_placement,unique=audit_unique)[site](public)
    e = endpoints(slot)
    private = {"growth":GR+"destructor","recover":RC+"clean","placement":RENEW+"composed",
               "unique":"Theseus.Applications.Owner.destroy"}[site]
    # Require the real closed term to reach the private root, then apply the
    # negative gate to this *same* checked term. An absent root is never success.
    return header+body+f"""
namespace RecoveryAudit
open Lean Theseus.Tests

def privateCut (env : Environment) : CoreM Unit := do
  let secret := ``{private}
  let clients := {names(e["client"])}
  let installed := {names(e["link"])}
  checkPass env clients [secret] []
  checkPass env installed [] [secret]
  let leaked ← try
    checkPass env installed [secret] []
    pure true
  catch _ =>
    pure false
  if leaked then throwError "accepted a client with provider cleanup"

set_option maxHeartbeats 16000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  privateCut (← getEnv)
  logInfo "{markers(slot)[-1]}"

end RecoveryAudit
"""


def support():
    """Public registries plus six known flat support modules and one syntax-only import."""
    same(str(Path(life.__file__).resolve()),str(ROOT/life.SELF),"lifetime support")
    same(str(Path(loop.__file__).resolve()),str(Path(__file__).resolve().with_name("b1_loop_cleanup.py")),"span reader")
    for path,pin in PINS.items():
        same(digest(ROOT/path),pin,"recovery input "+path)
    graph,native = p.support("growth","boundaries","matching")
    c = p.catalog
    refresh = WITNESSES|{U+"ClientEntry","Theseus.Applications.Owner","Theseus.Applications.OwnerEnd"}
    for root in refresh & graph.keys():
        graph[root] = dict(graph[root],compile=True)
    active = set()
    def visit(m):
        if m in graph or m.partition(".")[0] in c.EXTERNAL:
            return
        need(m not in active,"circular recovery dependency "+m)
        active.add(m)
        if m in FLAT:
            base,path = REC[:-1],REC+m+".lean"
        else:
            need(m.startswith("Theseus."),"unregistered module "+m)
            base,path = c.source(m)
        imports = c.imports(m,path)
        for dep in imports:
            visit(dep)
        local = m in FLAT or m in refresh or any(graph.get(x,{}).get("compile") for x in imports)
        graph[m] = dict(base=base,path=path,imports=imports,compile=local)
        active.remove(m)
    for mod in [*FLAT,*sorted(refresh),"Theseus.Framework.SelectionMode","Theseus.Logic.IntClients",
                "Theseus.RunTrace","Theseus.Library.Execution","Theseus.Logic.Transfer"]:
        visit(mod)
    need("RenewProgram" not in graph and not native,"ambiguous program provider")
    graph["RenewProgram"] = dict(base="@translations",path="RenewProgram.lean",
                                 imports=["Theseus.Syntax"],compile=True)
    native["RenewProgram"] = NATIVE
    return graph,native


def sources_for(case):
    result = life.checked_sources(case)
    for name,basenames in UNITS.items():
        if name not in case["graph"]:
            continue
        path = ROOT/case["graph"][name]["path"]
        actual = [s for s in path.read_text().splitlines() if s.startswith("-- ") and " SHA256 " in s
                  and not s.startswith("-- Declarations ")]
        files = ["examples/library/"+x for x in basenames]
        same(actual,["-- "+f+" SHA256 "+digest(ROOT/f) for f in files],"stale Unique unit "+name)
        result.update(files)
    if "RenewProgram" in case["graph"]:
        result.update(NATIVE["files"])
    return result


def boundaries(case,slot):
    site,public = mode(slot)
    graph,order = case["graph"],case["order"]
    opening = p.links.restrict(MEASURED,graph,case["native"])
    installed = p.links.restrict(LINK,graph,case["native"])
    same(opening["order"],order[:len(opening["order"])],"client order")
    same(installed["order"],order[:len(installed["order"])],"link order")
    provider,reach = {"growth":("GrowthProvider",MINI+"Witness"),
                      "recover":("BoundaryRecovery","Theseus.Applications.RecoverWitness"),
                      "placement":("RenewProgram","RecoveryReach"),
                      "unique":("Theseus.Applications.Owner",U+"Witness")}[site]
    need(order.index(MEASURED)<order.index(provider)<order.index(LINK)<order.index(reach)<order.index(REVIEW),
         "provider or witness before open client")
    need(({REVIEW,AUDIT,"RecoveryReach"}|WITNESSES).isdisjoint(installed["graph"]),"witness in installed link")
    prior = {"GrowthClient","GrowthLink","GrowthWitness","BoundaryLink","BoundaryControls","RenewLink",
             "RenewClient","ReplacementMain","ReplacementLink","Theseus.Applications.RecoverOpen",
             "Theseus.Applications.RecoverTrace","Theseus.Applications.RestoreResults"}
    need(prior.isdisjoint(graph),"old recovery result")
    private = {"GrowthOperation","GrowthProvider",MINI+"Implementation","BoundaryRecovery",
               "Theseus.Applications.RecoverActivated","Theseus.Applications.Owner",U+"ClientEntry",
               "Theseus.Applications.OwnerEnd","RenewProgram","RenewCancel","RenewFailure","RenewRecover"}
    need(private.isdisjoint(opening["graph"]),"private cleanup or translation in open proof")
    if site=="unique":
        need(set(UNITS).isdisjoint(opening["graph"]),"concrete Unique data in open proof")
    if site=="placement":
        same(graph[reach]["imports"],["RenewProgram","Theseus.Library.Execution"],"native witness isolation")
        same(graph["RenewProgram"],dict(base="@translations",path="RenewProgram.lean",
                                       imports=["Theseus.Syntax"],compile=True),"renew grammar")
    witness = p.links.restrict(reach,graph,case["native"])
    need(not ({MEASURED,LINK,REVIEW}|(private-{"RenewProgram"})) & witness["graph"].keys(),
         "dependent recovery witness")
    same(case["native"],{"RenewProgram":NATIVE} if site=="placement" else {},"native registration")
    units = {
        "growth":{MINI+"Library",MINI+"Program"},
        "recover":{"Theseus.Library.Guard.Recovered","Theseus.Library.Guard.Library"},
        "placement":{"RenewProgram"},"unique":set(UNITS)}
    same(sorted((life.NATIVE.keys()|UNITS.keys()|{"RenewProgram"}) & installed["graph"].keys()),
         sorted(units[site]),"installed translation identities")


def read_checks(slot,log):
    lines,expected = log.splitlines(),markers(slot)
    if slot["case"]=="placement":
        # The two physical owners force the eight resume equations independently.
        # AuditParts checks both copies, including their local proof terms.
        same(lines[:len(expected)-1],expected[:-1],"contract checks")
        same(lines[-1:],expected[-1:],"private cleanup gate")
        duplicates = lines[len(expected)-1:-1]
        wanted = [f"proof occurrence Theseus.Logic.resume.{family}_{i} in RenewCancel also resolves in RecoveryInput"
                  for family in ("eq","match_1.congr_eq") for i in range(1,5)]
        same(sorted(duplicates),sorted(wanted),"placement equation evidence")
    else:
        same(lines,expected,"recovery type and dependency checks")
    return lines


def evidence(slot):
    site,public = mode(slot)
    e = endpoints(slot)
    scopes = {
        "growth":([MINI+"Caller."+s for s in ("fill","rollbackRule","reuseRule","close")],
                  [MINI+"clientEntry",MINI+"clientValid"]),
        "recover":([RESTORE+"applyAttempt",RC+"clean"],[RC+"provider",RC+"observed"]),
        "placement":([RENEW+"directResult",RENEW+"composedResult",RENEW+"retire"],
                     [RENEW+"issue",RENEW+"endpoint",RENEW+"Failure.noStaleRead"]),
        "unique":([REPLACE+x for x in ("replace","readopt","acquire","clear")],
                  [REPLACE+x for x in ("noLoss","actualCuts","holes")])}
    movement,validity = scopes[site]
    return {"recovery-contracts":e["client"],"movement":movement,"validity-lemmas":validity}


class Recovery(p.Adapter):
    ROW = "recovery"
    INPUT_MODE = "contract-only"
    POLICY = "34820c536905f487897c7af158fa7075ceb65b0b9d1ceaa469a60cac9b890790"
    SELF,SITES,ARMS,MEASURED,AUDIT = SELF,SITES,ARMS,MEASURED,AUDIT
    endpoints = staticmethod(endpoints)
    controls = staticmethod(controls)
    support = staticmethod(support)

    def design(self,folder,slot,deps):
        texts = dict(design(slot),RecoveryAudit=audit(slot))
        case = p.graph(folder,texts,deps,AUDIT)
        boundaries(case,slot)
        return texts,case

    def inputs(self,case,slot,texts):
        return {loop.SELF,*PINS}|sources_for(case)

    def reports(self,case,slot,texts,logs):
        same(list(logs),case["order"],"compiler order")
        return self.projected(slot,texts,{m:logs[m] for m in texts})

    def projected(self,slot,texts,logs):
        same(list(logs),list(texts),"projection scope")
        observed = {m:read_prints(logs[m],roots) for m,roots in reports(slot).items()}
        if slot["case"]=="placement":
            same(logs["RecoveryReach"],"","independent reachability diagnostics")
        return dict(declarations=observed,checks=read_checks(slot,logs[AUDIT]),types=fixed(slot)[1])

    def prices(self,case,slot,texts,raw):
        bill = p.partition(case,texts,MEASURED,raw,PINS,sources_for(case))
        # Give the link its own source subtotal and keep the sum unchanged.
        cost = bill["byStage"]["projectedReview"].pop(LINK+".lean")
        bill["byStage"]["installation"] = {LINK+".lean":cost}
        bill["tokens"]["projectedReview"] -= cost
        bill["tokens"]["installation"] = cost
        same(sum(bill["tokens"].values()),bill["allTokens"],"recovery accounting")
        bill["evidence"] = evidence(slot)
        return bill


runner = Recovery()
project,sources = runner.project,runner.sources
bind,approved = runner.bind,runner.approved
produce,check = runner.produce,runner.check
