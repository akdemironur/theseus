"""Project two versions of the same traversal, including the indexed operation."""
import b1_projection as b
from b1_projected_laws import (FW,TEST,PARTS,Reviewed,add,chunk,unique,flatten,prints,read)
from b1_projection import same,need


DIRECT,SHARED = "specialized","shared"
INPUT, EXTRA, CONTROL, AUDIT = "RecordInput","RecordProjection","RecordControl","RecordAudit"
ENGINE = FW+"JointLoop.lean"
D = "Theseus.Framework.Dependencies"
J = "Theseus.Framework.JointLoop.Model."
TESTS = "Theseus.Tests."
P = "tests.framework."
TRIALS = {
    "scan":("JointLoop","JointSearch","invoke","method","Hit"),
    "drain":("JointDrain","JointDrain","clear","clearDecl","Removal"),
    "partial":("partial.Check","JointPartial","drainUntil","drainDecl","Walk"),
}
WITNESS = TESTS+"JointPartial.Witness."
REFERENCES = {DIRECT:TEST+"edits/Direct.lean",SHARED:TEST+"edits/SharedLoops.lean"}
PINS = {
    "Theseus/Framework/Binding.lean":"5a4874863367447748507f8fbdc6c9fb71313f0efc05e80637068cc518564d5e",
    "Theseus/Framework/Dependencies.lean":"2be8678be209e8462dc44bc14aa3058d8058a16eb89d084bf1bf8f8d5a288745",
    "Theseus/Framework/JointLoop.lean":"1777eb5fb9469c445359553530b2a55a75b0f5d3e480b26f48360738e487ad28",
    "Theseus/Framework/Revalidate.lean":"e815c27eda003e72b2960ceb63d4dc8c8d93314c2ddd87120a48e293904167a0",
    "Theseus/Inputs/IntList.lean":"3b71699ec08c55d0e58f51e419b19c4d47b2656ee6019abc2d519c8c973fa633",
    "Theseus/Library/IntList/Library.lean":"7167d468a1c65eaef60dc1e27ad73c028006abbf2fbc7bb2c696d2bf5a69b968",
    "Theseus/Inputs/Search.lean":"12575413c26b992e09e0f070f5aa7f269c9d1da277e77071c48fb9c989d6bf63",
    "Theseus/Library/Search/Library.lean":"747a3b39dcbaadd634f4fce8bbd4ab0fd8153d402d808f7478fb4371373745c1",
    "examples/library/int_list.hpp":"8212f0bde2481578f62c717128abb847d759441b0be8ac204c83f10e4a271cca",
    "examples/library/search.hpp":"fc0122b94574085537441ad12405606770140cd5bd938b85aa6c75b2f37f1116",
    "examples/library/search_selection.cpp":"179ae30ac576ab9265e087d78daf449d621f78ad3dc6acbe946b3706aa8e3c38",
    "tests/framework/AuditModules.lean":"2c5c977158c99b78c82f1d2cc48ad0e83f35af8a19ecd3a6b7b01e4fd7edfb95",
    "tests/framework/AuditParts.lean":"3f0e8db30ac4bdbf8bde23ac7e8c34742164ed971a6b37b1982ec9aa1e679e74",
    "tests/framework/JointDrain.lean":"7036704a5fbd382ab482fa9bbe2fdb397fd9a0b3886b42b7f423b2d86c19cc28",
    "tests/framework/JointLoop.lean":"e3816c427b7e6e298c96c13d5596f210a3eebad0c0877baf1274ca06dd70271e",
    "tests/framework/KernelDeps.lean":"2126b4370cf28df9d644611e99b190fb9250b6c81287a93a24c0bc2894d912f5",
    "tests/framework/edits/Direct.lean":"9c5653709866d99accec042b03a84315d1a8f0a6d503e55007d5e2e93257a92f",
    "tests/framework/edits/SharedLoops.lean":"33bc58f5fa29f667b9fa072ccb614d1da655bba95f2d9d7eb628f8d57d74a2a7",
    "tests/framework/partial/Check.lean":"1bd5d279c5f428d1713f4b6c4af5cb5ae0e52023d744b43d4adf42aa1ced0139",
    "tests/framework/partial/Controls.lean":"b1001cbba9721f313a7fd82bc8dada9f8f4f59d3c19780d18b5e5295b85f6f7f",
    "tests/framework/partial/Library.lean":"9d3cece466eac635b86ab70d1f8a673eabcb9dc0b267e5dcf71f76d503e65a31",
    "tests/framework/partial/Model.lean":"d7a18831ab9dacd32a18b6c60947bda64a1f479ad65e50bc44b7db97108aacd3",
    "tests/framework/partial/Witness.lean":"9634811a207dfe267a7a55ae0e8d84d63edda888a3772a41d390965b4056f2d9",
    "tests/framework/partial/list.hpp":"7fcf88d6aabad8891a5250c870b485978c429e5916d0dbe14c36aac54b0ec07f",
}


def scope(site):
    mod,ns,prior,decl,local = TRIALS[site]
    owner = TESTS+ns+"."
    return P+mod,owner,owner+prior,owner+decl,local


def qualified(site):
    return WITNESS if site=="partial" else scope(site)[1]


def transition(site,arm):
    # The two variants retain precisely the same arbitrary cursor, heap
    # equality, site, extents and one-step relation, including false tests.
    src=read(PINS,ENGINE)
    intro="""noncomputable section
namespace Theseus.Framework.JointLoop
open VC Library Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)
namespace Model
variable {σ α β : Type} {D : Model σ α β}
  {z start t : Cursor σ α} {u v w : Memory} {γ : GName}
  {p : Program} {site : Site p} {k : Code} {vs : Stack}

"""
    go = chunk(src,"theorem Laws.continueFrom ","theorem Laws.stop ")
    go = unique(go,"Laws.continueFrom","Laws.recordEdge")
    at = chunk(src,"theorem Laws.atTest ","/-- Projection to the original")
    at = unique(unique(at,"Laws.atTest","Laws.recordAt"),"laws.continueFrom","laws.recordEdge")
    if arm==SHARED:
        root=scope(site)[3]
        go=unique(go,"  exact ⟨_,_,laws.advance edge⟩",f"""  have fact := Dependencies.advance ``{root} laws edge
  have allSteps : D.Joint γ site z u v t (D.store t) := fact.evidence.2.2
  exact ⟨_,_,fact.charge,fact.ownership,allSteps.guard,allSteps.body,
    fact.remaining,allSteps.descent,allSteps.stable⟩""")
        at=unique(at,"    have stop := laws.stop seen",
                  f"    have stop := (Dependencies.stop ``{root} laws seen).stopped")
    else:
        same(arm,DIRECT,"record route")
    rule=chunk(src,"theorem Laws.rule ","end Model")
    rule=unique(unique(rule,"Laws.rule","Laws.recordRule"),"laws.atTest","laws.recordAt")
    return intro+go,at,rule+"end Model\nend Theseus.Framework.JointLoop\n\n"


def application(site):
    module,ns,old,_,_=scope(site)
    src=read(PINS,module.replace(".","/")+".lean")
    block=chunk(src,"namespace "+ns[:-1]+"\n",{
        "scan":"abbrev D :=", "drain":"def clearDecl :=", "partial":"def tail (k : Code)"}[site])
    if site=="scan":
        block+=chunk(src,"variable {p : Program}","def site (link")
    if site=="drain":
        block+=chunk(src,"variable {p : Program}","def site (link")
    name=old.split(".")[-1]
    proof=chunk(src,"theorem "+name+" ","#print axioms")
    proof=unique(proof,"theorem "+name+" ","theorem recordOperation ")
    proof=unique(proof,".rule ",".recordRule ") if site!="partial" else unique(proof,"lo.rule init","lo.recordRule init")
    return block+proof+"end "+ns[:-1]+"\n"


def excerpt(site,arm):
    # Rebuild the original local discriminator separately. It cannot enter
    # the full operation, whose continuation is universally quantified.
    ns=qualified(site).removeprefix(TESTS).rstrip(".")
    raw=read(PINS,REFERENCES[arm])
    first=chunk(raw,"namespace "+ns+"\n","end "+ns)
    direct=("direct" if arm==DIRECT else "shared")+scope(site)[4]
    text=unique(first,"theorem "+direct+" ","theorem recordLocal ")
    other=read(PINS,REFERENCES[SHARED if arm==DIRECT else DIRECT])
    peer=("shared" if arm==DIRECT else "direct")+scope(site)[4]
    same(chunk(text,"theorem recordLocal ",":= by"),
         chunk(other,"theorem "+peer+" ",":= by").replace("theorem "+peer+" ","theorem recordLocal "),
         "local proposition")
    return "import "+INPUT+"\n"+("import tests.framework.partial.Controls\n" if site=="partial" else "")+"""
noncomputable section
namespace Theseus.Tests
open Framework Framework.VC Logic Logic.Indexed Library Iris
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

"""+text+"end "+ns+"\nend Theseus.Tests\n"


def rejection(site):
    if site=="scan":
        return """
namespace Theseus.Tests.JointSearch
open Logic Logic.Indexed Library Library.Search Applications.Seek
theorem withoutSupport {p : Program} {w : Window D} {m : Memory} {F : Nat → Memory}
    (ops : Operations p w locs .object m F) (P : Assertion) :
    let z : Mark := ⟨w.last+1,[],0⟩
    (model ops P).slots z = 2 ∧ ¬(model ops P).Live z := by
  intro z
  refine ⟨rfl,?_⟩
  intro bad
  have miss : Suffix w m (w.last+1) [] := bad.owns
  have eq : w.last + 1 + 0 = w.last := miss.length
  omega
end Theseus.Tests.JointSearch
"""
    if site=="drain":
        return """
namespace Theseus.Tests.JointDrain
open Library Library.IntList
theorem withoutSupport (γ : Iris.GName) (s : Site) (xs : List Node) :
    let m : Memory := {blocks := #[]}
    let M := model γ m s xs .live
    M.slots (first m xs) = xs.length ∧ ¬M.Live (first m xs) := by
  intro m M
  refine ⟨cost γ s xs .live (first m xs).state xs,?_⟩
  intro bad
  have g : Guarded m := bad.owns.2
  exact g.nz rfl
end Theseus.Tests.JointDrain
"""
    return ""


class RecordLoop(Reviewed):
    ROW,SELF = "record-loop",b.BASE+"b1_record_loop.py"
    SITES,ARMS = list(TRIALS),[DIRECT,SHARED]
    POLICY = "fc83bdd4a1e0e19e97a2355c2333c3c0c2a31614e8f38ac6357e0957187ac982"
    MEASURED,AUDIT,PINS = INPUT,AUDIT,PINS
    EMBEDDED = b.links.SOURCES

    def support(self):
        graph,native=b.support("scan","joint","agreement")
        same(native,{},"translated support")
        add(graph,D,True)
        return graph,native

    def archives(self,site):
        return {ENGINE,*REFERENCES.values(),scope(site)[0].replace(".","/")+".lean"}

    def endpoints(self,slot):
        site,arm=slot["case"],slot["arm"]
        return dict(projection=[qualified(site)+"recordLocal",J+"Laws.recordEdge"],
                    joint=[J+"Laws.recordAt",J+"Laws.recordRule"],
                    operation=[scope(site)[1]+"recordOperation"])

    def controls(self,slot):
        site=slot["case"]
        if site=="partial":
            return {"proof:cost-without-support":[WITNESS+"missingSupport"],
                    "proof:mismatched-transition":[WITNESS+"matched",WITNESS+"incompatible"]}
        return {"proof:cost-without-support":[qualified(site)+"withoutSupport"]}

    def sections(self,site,arm):
        imports="import "+scope(site)[0]+"\n"+("import "+D+"\n" if arm==SHARED else "")
        edge,accumulated,rule=transition(site,arm)
        return dict(imports=imports,transition=edge,guardAndLoop=accumulated,
                    indexed=rule,operation=application(site))

    def body(self,site,arm):
        slot=dict(case=site,arm=arm)
        roles=self.endpoints(slot)
        code="".join(self.sections(site,arm).values())
        loc=excerpt(site,arm)+prints(flatten(roles))
        ctrl="import "+EXTRA+"\n"+rejection(site)+prints(flatten(self.controls(slot)))
        return {INPUT:code,EXTRA:loc,CONTROL:ctrl}

    def boundary(self,case,site,arm):
        initial=b.links.restrict(INPUT,case["graph"],case["native"])
        same(case["order"][:len(initial["order"])],initial["order"],"loop prefix")
        need({scope(site)[0],INPUT} <= set(initial["graph"]),"selected operation")
        need(set(initial["graph"]).isdisjoint({P+"partial.Controls",P+"partial.Witness",EXTRA,CONTROL,
            "SharedLoops","Direct"}),"example supplied to operation")
        same(D in initial["graph"],arm==SHARED,"record import")
        same(case["native"],{},"unexpected native")

    def evidence(self,site,arm):
        module,ns,original,_,_=scope(site)
        slot=dict(case=site,arm=arm)
        ep=self.endpoints(slot)
        local,edge=ep["projection"]
        at,rule=ep["joint"]
        operation=ep["operation"][0]
        bad=[original,local,J+"Laws.rule",J+"Laws.atTest",WITNESS.rstrip(".")]
        if arm==SHARED:
            extra=[D+".advance",D+".Fact.charge",D+".Fact.ownership",D+".Fact.remaining"]
            stop=[D+".stop",D+".Fact.stopped"]
            no=[J+"Laws.continueFrom"]
            local_need=(stop if site=="scan" else extra[:-1] if site=="drain" else extra+stop)
            local_ban={"scan":[ns+"stopNonempty"],"drain":[],
                       "partial":[WITNESS+x for x in ("firstJoint","secondJoint","paidStop")]}[site]
        else:
            extra,stop,no=[],[],[D]
            local_need={"scan":[ns+"stopNonempty"],"drain":[J+"Laws.advance"],
                        "partial":[WITNESS+x for x in ("firstJoint","secondJoint","paidStop")]}[site]
            local_ban=[D]
        checks=[
            (operation,bad+no,[rule,at,edge,ns+"laws",J+"Laws.cleanup",J+"Laws.stop",
                               J+"Prefix.advance",J+"Laws.advance",*extra,*stop]),
            (edge,no,[J+"Laws.advance",*extra]),
            (at,no,[edge,J+"Laws.stop",J+"Joint.charge",J+"Prefix.advance",*stop]),
            (local,[operation,original,*local_ban],[ns+"laws",*local_need])]
        types=[(edge,J+"Laws.continueFrom"),(at,J+"Laws.atTest"),(rule,J+"Laws.rule"),(operation,original)]
        groups=[([INPUT],bad+no,[operation,rule,edge,at]),([EXTRA],[],[local])]
        if site!="partial":
            groups.append(([CONTROL],[],flatten(self.controls(slot))))
        else:
            groups.append(([P+"partial.Controls"],[],flatten(self.controls(slot))))
        return checks,types,groups


assign=RecordLoop()
project,sources,produce,check=assign.project,assign.sources,assign.produce,assign.check
