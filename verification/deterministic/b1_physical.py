"""Manual Plan.run, explicit cost/ownership constructor and inferred edit walk."""
import b1_loopcuts as b
from b1_loopcuts import p,t,NS,FW,cut,part,need,same

SELF = p.BASE+"b1_physical.py"
PINS = {
    "Theseus/Library/IntList/Links.lean": "3f3a8b12fff0aaeac184106272b47a5f03c54bef9e9a4993519dfaeb55270070",
    "Theseus/Library/Search/Links.lean": "bd1a717733fd907aed4f430080bd3ce1149bb68b60219031fcd21e8bc22492b8",
    "tests/framework/JointDrain.lean": "7036704a5fbd382ab482fa9bbe2fdb397fd9a0b3886b42b7f423b2d86c19cc28",
    "tests/framework/JointLoop.lean": "e3816c427b7e6e298c96c13d5596f210a3eebad0c0877baf1274ca06dd70271e",
    "tests/framework/PhysicalCalls.lean": "5fb99d20e1ca2163e844e69caa6d6f0589cd6d07998b50ff80082b5dbf60b807",
    "tests/framework/PhysicalControls.lean": "db760fa83bc2a8183b86d2d6d4b8e6ee3986914f966669432c58a6c51609574c",
    "tests/framework/PhysicalDrain.lean": "08b28fa1a69903e160422086ecb3e8fd179b450f7dd4e515c5c373cb11103c26",
    "tests/framework/PhysicalPartial.lean": "9e81b05af4a3b5d4e517a2f97b395e27993adb15f3e3d875377bd639625eb774",
    "tests/framework/PhysicalSearch.lean": "7c7805d1fd7e7db3932acb1ca73dc993c20ba612c23b7c22ac2cf8acc08bde72",
    "tests/framework/partial/Check.lean": "1bd5d279c5f428d1713f4b6c4af5cb5ae0e52023d744b43d4adf42aa1ced0139",
    "tests/framework/partial/Controls.lean": "b1001cbba9721f313a7fd82bc8dada9f8f4f59d3c19780d18b5e5295b85f6f7f",
    "tests/framework/partial/Explicit.lean": "6a51fc181569b9f57c34469b536fe346d3d49ec7026d60f4e51a66543afe1544",
    "tests/framework/partial/Local.lean": "a69f2931f23f2b9c9a2dc5e2bf41552fd83263cec1b938eac5431b7275ca6615",
    "tests/framework/partial/Manual.lean": "dca3429379728d42fef8085744a310a043f082445fe0d999f4788919a33582ea",
    "tests/framework/partial/Model.lean": "d7a18831ab9dacd32a18b6c60947bda64a1f479ad65e50bc44b7db97108aacd3",
    "tests/framework/partial/RouteControls.lean": "82466e9ecb96090f03b2dabc49222354f2291519341c4da94c6cee2f04bbee28",
    "tests/framework/partial/Separate.lean": "8c2f48b1a6a33924c781838ea5be6ab1b2fd41f2dfb9ba2d42c60c35185d37c7",
    "tests/framework/partial/Witness.lean": "9634811a207dfe267a7a55ae0e8d84d63edda888a3772a41d390965b4056f2d9"
}
BASE, INPUT, REVIEW, CTRL, AUDIT = "LoopFacts","LoopInput","LoopBoundary","LoopControls","LoopAudit"
PH = FW+"Physical."
SEP = FW+"SeparateLoop."
WA = NS+"JointPartial.Witness."
RC = NS+"RouteControls."
SITE = {
    # manual cost and ownership, open adapter, manual, explicit, inferred, method, position
    "scan":((38,90),(183,228),(115,120),(14,19),(14,56),"method",2),
    "drain":((92,132),(251,298),(121,125),(20,24),(60,109),"clearDecl",0),
    "partial":((134,181),(319,363),(126,130),(25,29),(113,156),"drainDecl",0),
}
FUNC = {"scan":"invoke","drain":"clear","partial":"drainUntil"}
TAB = {"scan":"PhysicalSearch","drain":"PhysicalDrain","partial":"PhysicalPartial"}


def inferred(s):
    return s["arm"]=="inferred"


def manual(s):
    return s["arm"]=="manual-plan"


def subject(s):
    if inferred(s):
        return b.namespace(s["case"])+"inferred"
    return NS+("Manual." if manual(s) else "Explicit.")+{"scan":"scan","drain":"clear","partial":"untilKey"}[s["case"]]


def partial(nodes, base):
    nodes["LoopLocal"] = t.imported([base,b.PART])+b.body("partial/Local")
    nodes["LoopModel"] = t.imported(["LoopLocal"])+b.body("partial/Model")
    nodes["LoopPartial"] = t.imported(["LoopModel"])+part("Check",(2,99),(137,137))


def positive(s):
    site = s["case"]
    facts,adapter,direct,constructor,derived,_,_ = SITE[site]
    nodes = {BASE:b.basis(site)}
    root = BASE
    if site == "partial":
        partial(nodes,BASE)
        root = "LoopPartial"
    if inferred(s):
        if site=="partial":
            nodes["LoopDrop"] = t.imported([root,FW+"Physical"])+b.body("PhysicalDrain")
            root = "LoopDrop"
        nodes["LoopEffects"] = t.imported([root,FW+"Physical"])+b.body(TAB[site])
        nodes[INPUT] = t.imported(["LoopEffects",FW+"PhysicalWalk"])+cut("PhysicalCalls",(10,12),derived)
        nodes[INPUT] += "end "+b.namespace(site)[:-1]+"\n"
    else:
        nodes["LoopEffects"] = t.imported([root,FW+"SeparateLoop"])+part("Separate",(10,37),facts,adapter)
        nodes["LoopEffects"] += f"end {site.capitalize()}\nend Theseus.Tests.Separate\n"
        operation = part("Manual",(2,114),direct) if manual(s) else part("Explicit",(2,13),constructor)
        nodes[INPUT] = t.imported(["LoopEffects"])+operation+"end "+NS+("Manual" if manual(s) else "Explicit")+"\n"
    return nodes


def traverse(s):
    """Rebuild the original two-phase traversal from the same construction being measured."""
    text = t.once(cut("JointDrain",(216,224)), "theorem traversal ", "theorem inEitherPhase ")
    text += "  have lo : SeparateLoop.Run M γ (site link) := by\n"
    if inferred(s):
        text += """    have checked : Physical.Checked (PhysicalDrain.table m s) M γ (site link) :=
      PhysicalDrain.verified link ok
    constructor
    intro a tail vals live normal
    obtain ⟨z,atoms,done,summary,_,path⟩ := checked.walk (vs := vals) live normal
    refine ⟨z,done,?_,path⟩
    rw [summary.edits.frame.size,summary.exactCost]
"""
    else:
        route = "Manual.run" if manual(s) else "SeparateLoop.combine"
        text += f"""    exact {route} (laws link ok) Separate.Drain.byHandCost Separate.Drain.byHandOwn
"""
    return text+cut("JointDrain",(226,250))


LINK = {
    "scan": ("Theseus/Library/Search/Links.lean", (13,14), "linkCursor", "cursor"),
    "drain": ("Theseus/Library/IntList/Links.lean", (8,9), "linked", "program"),
}


def canonical(s):
    site = s["case"]
    selected = subject(s)
    ns = b.namespace(site)
    imports = {"scan":["Theseus.Library.Search.Cursor"],"drain":["Theseus.Library.IntList.Program",FW+"SeparateLoop"],"partial":[]}
    text = t.imported([INPUT,*imports[site]])+b.header(site)
    goal = t.once(b.goal(site),"theorem "+FUNC[site]+" ","theorem canonical ")
    text += "\n"+goal+b.apply(selected,site)
    if not inferred(s) and site!="drain":
        # The launched Separate.Target quantifies the same parameters in a different order.
        args = "w xs m k vs γ" if site=="scan" else "γ s xs a g key m k vs"
        suffix = " p" if site=="scan" else ""
        text += f"""
theorem recovered : Separate.{site.capitalize()}.Target{suffix} := by
  intro {args}
  exact canonical

"""
    if site!="partial":
        f, span, old, client = LINK[site]
        text += "\n"+t.once(t.read(f,span),"theorem "+old+" ","theorem projectedLink ")+"\n"
        linked = t.once(goal,"theorem canonical ","theorem linkedCall ")
        linked = t.once(linked,"(link : Header.Linked library p) ","")
        linked = t.once(linked,"Invocation γ p " if site=="scan" else "Offers p ",
                        "Invocation γ cursor " if site=="scan" else "Offers program ")
        text += linked + b.apply("canonical",site).replace(" link"," projectedLink")
    if site=="drain":
        text += "\n"+traverse(s)
    return text+"end "+ns[:-1]+"\n"


def witness(s):
    text = t.imported([REVIEW,"LoopPartial"])+part("Witness",(2,108 if s["case"]=="partial" else 74))
    if s["case"]=="partial":
        text += t.once(part("Witness",(109,116)),"drainUntil","canonical")
        text += """
theorem payments :
    2*(consumed 7 input).length+2 = 6 ∧ 2*(consumed 9 input).length+2 = 8 ∧
      2*(consumed 7 []).length+2 = 2 := ⟨rfl,rfl,rfl⟩

"""
        # Each instance applies the selected call to the actual framed states.
        for name,m,xs,key,h in (("cut","(populated 7)","input","7","(filled 7)"),
                               ("full","(populated 9)","input","9","(filled 9)"),
                               ("emptyRun","vacant","[]","7","empty")):
            sign = part("Witness",(109,111)).split(" {k : Code}",1)[1]
            sign = sign.replace(" m (pre γ xs key)"," "+m+" (pre γ "+xs+" "+key+")")
            sign = sign.replace("post γ m receiver xs ref 0 key","post γ "+m+" receiver "+xs+" ref 0 "+key)
            text += f"theorem {name} {{k : Code}}"+sign+f"  exact {h}.invoke ordinary\n\n"
    return text+"end "+WA[:-1]+"\n"


def controls(s):
    # Non-inferred and inferred arms both have these later, separate checks.
    site = s["case"]
    _,_,_,_,_,method,i = SITE[site]
    text = t.imported(["LoopFixture",FW+"Physical",FW+"SeparateLoop",FW+"Projection"])
    text += part("Controls",(2,41),(77,85))
    text += """
theorem unpaidStop (γ : GName) :
    ((D γ).tested afterY).blocks.size ≠ ((D γ).store afterY).blocks.size := by
  have h := (paidStop γ).2.2
  omega

end Theseus.Tests.JointPartial.Witness

"""
    if not manual(s):
        text += part("Manual",(6,15),(41,60))+"end Theseus.Tests.Manual\n"
    text += part("RouteControls",(8,52))+"end Theseus.Tests.RouteControls\n"
    text += """
namespace Theseus.Tests.PhysicalControls
open Framework Framework.Physical Logic Logic.Indexed Library
""" + cut("PhysicalControls",(11,22))+"""
end Theseus.Tests.PhysicalControls
"""
    ns=b.namespace(site)[:-1]
    return text+f"""
namespace {ns}
open Framework Framework.VC
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
private def testAt (j : Nat) : Bool :=
  match loopSite {method} j with
  | .ok picked =>
    match Part.test picked.statement with
    | .ok _ => true
    | .error _ => false
  | .error _ => false

theorem wrongSite : testAt {i} = true ∧ testAt {i+1} = false := ⟨rfl,rfl⟩
end {ns}
"""


class Physical(b.Review):
    POLICY = "c817197892a4d03cd539db455b3b4481a1a2134320dfcc5c7821bc3ba74d82c3"
    ROW, SELF, SITES, ARMS = "physical",SELF,list(SITE),["manual-plan","constructor","inferred"]
    INPUT_MODE = "annotated"
    PINS, MEASURED, AUDIT = PINS,INPUT,AUDIT
    CHARGES = ["effect-records","selection","invariant","progress","generated-fields"]

    def templates(self,s):
        stems = ["JointDrain","partial/Local","partial/Model","partial/Check","partial/Witness",
                 "partial/Controls","partial/Manual","partial/RouteControls","PhysicalControls"]
        if s["case"]=="scan":
            stems.append("JointLoop")
        if inferred(s):
            stems.extend([TAB[s["case"]],"PhysicalCalls"])
            if s["case"]=="partial":
                stems.append("PhysicalDrain")
        else:
            stems.append("partial/Separate")
            if not manual(s):
                stems.append("partial/Explicit")
        return [b.path(k) for k in stems]+([LINK[s["case"]][0]] if s["case"] in LINK else [])

    def controls(self,s):
        return {"selection:wrong-site":b.namespace(s["case"])+"wrongSite",
                "proof:missing-progress":RC+"stalledRejected",
                "proof:missing-support":WA+"missingSupport",
                "proof:missing-final-payment":WA+"unpaidStop",
                "proof:missing-preservation":RC+"frozenRejected",
                "proof:nondeterministic-cost":NS+"PhysicalControls.wrongCost"}

    def endpoints(self,s):
        ns = b.namespace(s["case"])
        law,walk = ((PH+"Checked.rule",PH+"Checked.walk") if inferred(s) else
                    (FW+"VC.Plan.run",NS+"Manual.run") if manual(s) else (SEP+"combine",SEP+"Costs.execute"))
        return dict(law=law,traversal=walk,operation=ns+"canonical",
                    link=WA+"Initial.invoke" if s["case"]=="partial" else ns+"linkedCall")

    def roots(self,s):
        roles = self.endpoints(s)
        out = [subject(s),roles["operation"],roles["link"]]
        if not inferred(s) and s["case"]!="drain":
            out.append(b.namespace(s["case"])+"recovered")
        if s["case"]=="partial":
            out.extend(WA+n for n in ("Initial.issue","cut","full","emptyRun","payments"))
        if s["case"]=="drain":
            out.append(b.namespace("drain")+"inEitherPhase")
        return out+list(self.controls(s).values())+[RC+"repaired",NS+"PhysicalControls.wrongEndpoint"]

    def equal(self,s):
        ns = b.namespace(s["case"])
        expected = ns+("canonical" if inferred(s) or s["case"]=="drain" else "recovered")
        return [(subject(s),expected)]

    def lean(self,s):
        texts = positive(s)
        texts[REVIEW] = canonical(s)
        if s["case"]!="partial":
            base = BASE
            if s["case"]=="scan":
                base = "LoopList"
                texts[base] = b.basis("drain")
            partial(texts,base)
        texts["LoopFixture"] = witness(s)
        texts[CTRL] = controls(s)
        return texts

    def scope(self,s,case,texts,visible):
        same([k for k in texts if k in visible["graph"]],list(positive(s)),"premature control")
        need(not any(k in visible["graph"] for k in ("Theseus.Library.Search.Cursor","Theseus.Library.IntList.Program")),
             "premature client")
        for k in ("invoke","drainUntil","traversal"):
            need(not any("theorem "+k+" " in text for text in texts.values()),"original proof visible")
        need(not any("theorem clear " in body for m,body in texts.items() if m!=INPUT),"original clear")
        same("theorem inferred " in texts[INPUT],inferred(s),"wrong call route")
        same("theorem run " in texts[INPUT],manual(s),"manual plan visible")

    def edges(self,s):
        ns,ep = b.namespace(s["case"]),self.endpoints(s)
        blocked = [NS+"JointSearch.invoke",NS+"JointDrain.traversal",NS+"JointDrain.clear",
                   NS+"JointPartial.drainUntil",WA[:-1],NS+"RouteControls","Theseus.run","Theseus.initial_sound",
                   FW+"JointLoop.Model.Laws.rule",FW+"JointLoop.Model.Laws.atTest"]
        required = [ep["law"],ep["traversal"],ns+"laws",ns+"leave"]
        if inferred(s):
            blocked += [NS+"Manual",NS+"Explicit",NS+"Separate",SEP[:-1]]
            effect = NS+TAB[s["case"]]+"."
            required += [PH+n for n in ("Accumulated.extend","Table.Matches.next","Table.Matches.last",
                                        "Table.Matches.cost","Edits.frame")]
            required += [effect+"verified",effect+"matchesPlan",FW+"JointLoop.Model.Laws.advance",
                         FW+"JointLoop.Model.Laws.stop",FW+"JointLoop.Model.Laws.cleanup",
                         NS+("PhysicalSearch.move" if s["case"]=="scan" else "PhysicalDrain.consumeEdits")]
            if s["case"]=="partial":
                required.append(effect+"comparison")
        else:
            blocked += [PH[:-1],SEP+"inferCosts",SEP+"inferResources",FW+"JointLoop.Model.Laws.advance",
                        FW+"JointLoop.Model.Laws.stop"]
            sep = NS+"Separate."+s["case"].capitalize()+"."
            required += [SEP+"Run.rule",SEP+"Resources.history",sep+"byHandOwn",sep+"byHandCost",sep+"realize"]
            if manual(s):
                blocked += [SEP+"combine",SEP+"Costs.execute"]
                required.append(NS+"Manual.enterTest")
            else:
                blocked += [NS+"Manual",FW+"VC.Plan.run"]
        out = [(subject(s),blocked,required),(ep["operation"],blocked,[subject(s)])]
        if s["case"]=="partial":
            out.append((ep["link"],[],[ep["operation"]]))
            out.extend((WA+n,[],[ep["link"]]) for n in ("cut","full","emptyRun"))
        else:
            out.append((ep["link"],blocked,[ep["operation"],ns+"projectedLink"]))
        if s["case"]=="drain":
            required = [ns+"laws",ns+"exhausted",SEP+"Run.traversal",ep["traversal"]]
            required += [NS+"PhysicalDrain.verified"] if inferred(s) else [ep["law"]]
            out.append((ns+"inEitherPhase",[ns+"traversal",FW+"JointLoop.Model.Laws.traversal"],required))
        return out

    def inspect(self,s,texts,logs):
        return dict(sharedRefusals=[k for k in self.controls(s) if not k.startswith("selection:")],
                    actualSite=SITE[s["case"]][-1], route=subject(s))

    def charges(self,s):
        effects = ["LoopEffects"]+(["LoopDrop"] if inferred(s) and s["case"]=="partial" else [])
        selection = [BASE]+(["LoopLocal","LoopModel","LoopPartial"] if s["case"]=="partial" else [])
        return {"effect-records":effects, "selection":selection, "invariant":selection+effects,
                "progress":[BASE,INPUT], "generated-fields":effects+[INPUT]}


runner=Physical()
project,sources=runner.project,runner.sources
bind,approved=runner.bind,runner.approved
produce,check=runner.produce,runner.check
