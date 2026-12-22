"""Eager and recipe proofs at the same seven indexed operation judgments."""
import json
import re
import b1_loopcuts as b
from b1_loopcuts import p, t, need, same, NS, FW, cut

SELF = p.BASE+"b1_plan.py"
PINS = {
    "tests/framework/JointDrain.lean": "7036704a5fbd382ab482fa9bbe2fdb397fd9a0b3886b42b7f423b2d86c19cc28",
    "tests/framework/JointLoop.lean": "e3816c427b7e6e298c96c13d5596f210a3eebad0c0877baf1274ca06dd70271e",
    "tests/framework/plan/ExtractionCalls.lean": "e4726dcee09a8e573f66bcf3b295fd5461c92a9d69bfc05fc929b501af311950",
    "tests/framework/plan/ExtractionSites.lean": "e6b66348475b08cd39c1082df2aea87ad8ccc48087c5a0131a9bb535e77cdb8e",
    "tests/framework/plan/RecipeControls.lean": "48844f7096e7e858b9d309e1742d5436afb2821fa5204bae7c7f185ada531d47",
    "tests/framework/plan/RecipeDrain.lean": "a4c7d40452a7b630790a311ce9f30178675cc9c06adbce15b44ba3bff51f39a9",
    "tests/framework/plan/RecipeScan.lean": "29477877651fdc5cc958a560b6a64b58bc4a9fa74cf0b5244ecca9efdad88728",
    "tests/framework/plan/RecipeSpatial.lean": "2bba02f3817f6134e782a84f8b19f7941191332f140c8e0dd25984d7d3225436"
}
INPUT, REVIEW, AUDIT = "RecipeInput","RecipeBoundary","RecipeReport"
EX = NS+"Extraction."
CTRL = "RecipeControls."
NAMES = {"borrow":["prefixStore","restoreRange","lendRange"],"owned":["pointeeStore"],
         "scan":["invoke"],"drain":["traversal","clear"]}
# Each public script's positive instructions and, where present, its manual discharge.
ROWS = {"prefixStore":(12,32,24,32), "pointeeStore":(34,55,46,51),
        "restoreRange":(57,78,74,78), "lendRange":(80,87,85,87),
        "invoke":(16,57,23,57), "traversal":(16,56,25,56), "clear":(58,106,60,106)}
SPAN = {"prefixStore":(11,17),"pointeeStore":(20,26),"restoreRange":(29,31),"lendRange":(34,36)}


def eager(s):
    return s["arm"]=="eager"


def target(s, name):
    if name in SPAN:
        return EX+("Eager." if eager(s) else "Planned.")+name
    return b.namespace(s["case"])+(name if eager(s) else "planned"+name.capitalize())


def reference(s, name):
    return (EX if name in SPAN else b.namespace(s["case"]))+"verified"+name[:1].upper()+name[1:]


def plan(name,*spans):
    f = "RecipeSpatial" if name in SPAN else "RecipeScan" if name=="invoke" else "RecipeDrain"
    return cut("plan/"+f,*spans)


def instructions(name):
    _,_,a,z = ROWS[name]
    return plan(name,(a,z))


def outline(name):
    result,stack = [],[[]]
    for line in instructions(name).splitlines():
        if not line.startswith("  | "):
            continue
        m = re.match(r"^  \| (\[[0-9,]*\]) (by_hand$|\d+ =>)",line)
        need(m and stack, "invalid reviewed instruction")
        pos = json.loads(m[1])
        same(pos, stack.pop(), "instruction order")
        manual = m[2]=="by_hand"
        count = 0 if manual else int(m[2].split()[0])
        stack.extend(pos+[i] for i in reversed(range(count)))
        result.append(dict(path=pos,manual=manual,children=count,route=None))
    need(result and not stack and len(result)<=256,"incomplete script")
    return result


def facts(s):
    # The replay sees only the return wand. Eager gets its own three routing laws.
    src = "plan/ExtractionSites"
    if not eager(s):
        content = cut(src,(1,9),(22,29))
    elif s["case"]=="borrow":
        content = cut(src,(1,44),(58,67))
    else:
        content = cut(src,(1,32),(45,57))
    return content+"\nend Theseus.Tests.Extraction\n"


def spatial(s):
    incoming = t.imported(["RecipeFacts"])
    if eager(s):
        cuts = [(11,19),(29,37)] if s["case"]=="borrow" else [(20,28)]
        return incoming + cut("plan/ExtractionCalls",(2,10),*cuts,(39,39))+"\nend Theseus.Tests.Extraction\n"
    text = incoming + "import Theseus.Framework.Reconstruction\n" + plan("prefixStore",(4,11))
    for name in NAMES[s["case"]]:
        a,z,*_ = ROWS[name]
        # Both failed attempts are kept at the real target, in the later control module.
        text += plan(name,(57,59),(72,78)) if name=="restoreRange" else plan(name,(a,z))
        text += "\n"
    return text+"end Theseus.Tests.Extraction.Planned\n"


def loop(s):
    site = s["case"]
    if eager(s):
        body = cut("JointLoop",(196,230)) if site=="scan" else cut("JointDrain",(215,250),(307,351))
        return "import RecipeFacts\n\n"+b.header(site)+"\n"+body+"end "+b.namespace(site)[:-1]+"\n"
    return t.imported(["RecipeFacts",FW+"Reconstruction"])+b.body("plan/Recipe"+site.capitalize())


def boundary(s):
    site = s["case"]
    head = t.imported([INPUT,"RecipeFailures"])
    if site in ("borrow","owned"):
        head += "import Theseus.Applications.Spatial\n\n"+cut("plan/ExtractionCalls",(3,7))
        ns = EX
    else:
        head += b.header(site)
        ns = b.namespace(site)
    for n in NAMES[site]:
        if n in SPAN:
            signature = cut("plan/ExtractionCalls",SPAN[n]).rstrip()+" by\n"
            args = {"prefixStore":" atIndex rhs lhs","pointeeStore":" rhs lhs"}.get(n,"")
            proof = "  exact "+target(s,n)+args+"\n"
        else:
            signature = b.goal(site,n=="traversal")
            proof = b.apply(target(s,n),site,n=="traversal")
        head += "\n"+t.once(signature,"theorem "+n,"theorem verified"+n[:1].upper()+n[1:])
        head += "  check_recipe_rollback\n    cpp_reconstruct against False\n    | [] by_hand\n"
        if n=="restoreRange":
            head += plan(n,(60,71))
        if not eager(s):
            head += "  cpp_recipe?\n"+instructions(n)
        head += proof
    return head+"\nend "+ns[:-1]+"\n"


class Plan(b.Review):
    POLICY = "105a4b7f85dcc4873fd3a0e18ffadcef6401a2b0b0e6c41fa4dad481292cd7e5"
    ROW, SELF, SITES, ARMS = "plan",SELF,list(NAMES),["eager","direct-replay"]
    PINS, MEASURED, AUDIT = PINS,INPUT,AUDIT
    CHARGES = ["instructions","reconstruction","proof-nodes"]

    def templates(self,s):
        files = ["plan/RecipeControls"]
        if s["case"] in ("borrow","owned"):
            files += ["plan/ExtractionCalls","plan/ExtractionSites","plan/RecipeSpatial"]
        else:
            files += ["JointLoop" if s["case"]=="scan" else "JointDrain"]
            if not eager(s):
                files += ["plan/Recipe"+s["case"].capitalize()]
        return [b.path(k) for k in files]

    def controls(self,s):
        return {"replay:"+k: CTRL+"transaction" for k in
                ("malformed","stale","ill-typed","truncated","shuffled-discharge")}

    def endpoints(self,s):
        names = NAMES[s["case"]]
        return dict(plan=[target(s,n) for n in names], indexed=[reference(s,n) for n in names],
                    operation=[("Theseus.Applications.Spatial."+n if n in SPAN else reference(s,n)) for n in names])

    def roots(self,s):
        result = self.endpoints(s)
        return result["plan"]+result["indexed"]+[CTRL+n for n in ("transaction","adjacent","emptyOutline","preview")]

    def equal(self,s):
        return [(target(s,n),reference(s,n)) for n in NAMES[s["case"]]]+[
            (target(s,n),"Theseus.Applications.Spatial."+n) for n in NAMES[s["case"]] if n in SPAN]

    def lean(self,s):
        spatial_case = s["case"] in ("borrow","owned")
        return {"RecipeFacts":facts(s) if spatial_case else b.basis(s["case"]),
                INPUT:spatial(s) if spatial_case else loop(s),
                "RecipeFailures":cut("plan/RecipeControls",(1,None)), REVIEW:boundary(s)}

    def scope(self,s,case,texts,visible):
        pos = visible["graph"]
        need(set(pos)&set(texts)=={"RecipeFacts",INPUT}, "control or rival visible")
        need("Theseus.Applications.Spatial" not in pos, "reference visible")
        same(FW+"Reconstruction" in pos,not eager(s),"reconstruction import")
        same(texts[INPUT].count("cpp_reconstruct against"),0 if eager(s) else len(NAMES[s["case"]]),"actual commands")
        same(texts[REVIEW].count("  cpp_recipe?"),0 if eager(s) else len(NAMES[s["case"]]),"actual outlines")
        for n in NAMES[s["case"]]:
            decl = target(s,n).split(".")[-1]
            same(texts[INPUT].count("theorem "+decl+" "),1,"positive judgment")
            if not eager(s):
                same(texts[INPUT].count(instructions(n)),1,"recipe instruction bytes")
                same(texts[REVIEW].count(instructions(n)),1,"preview instruction bytes")
                outline(n)

    def edges(self,s):
        result = []
        flip = dict(s,arm="direct-replay" if eager(s) else "eager")
        blocked = [FW+"VC.Reconstruction",FW+"VC.Inspect","Theseus.Applications.Spatial", EX+"checked",
                   "Theseus.Applications.Seek.Operations.traverse","Theseus.Applications.Seek.implementationAt",
                   "Theseus.Applications.Seek.genericAt","Theseus.Applications.Nodes.clear",
                   "Theseus.Applications.Nodes.clearPath","WhileSearch","WhileDrain","Theseus.run","Theseus.initial_sound",
                   *[target(flip,n) for n in NAMES[s["case"]]]]
        if not eager(s):
            blocked.extend([EX+"Routes",EX+"direct"])
        for n in NAMES[s["case"]]:
            if n in SPAN:
                tk = FW+"Take."
                sl = "Theseus.Logic.Indexed.slice."
                used = {"restoreRange":[sl+"join",tk+"pair"],"lendRange":[sl+"split",tk+"left"]}.get(n)
                if not used:
                    used = [FW+"ResourceLaw.applyStore",tk+"focus",tk+"right",EX+"putBack",tk+"restore",
                            sl+"focus" if n=="prefixStore" else "Theseus.Library.Unique.asset.borrow"]
                if eager(s):
                    used += [EX+"direct",EX+"Routes."+n]
            else:
                ns = b.namespace(s["case"])
                laws = FW+"JointLoop.Model.Laws."
                used = [ns+"laws",laws+"advance",laws+"stop"]
                used += [ns+"exhausted",laws+"traversal"] if n=="traversal" else [
                    ns+("start" if n=="invoke" else "enter"),ns+"leave",laws+"rule"]
                if n=="clear":
                    used.append(ns+"effect")
            others = [target(s,k) for k in NAMES[s["case"]] if n!=k]
            result.extend([(target(s,n),blocked+others,used),(reference(s,n),blocked,[target(s,n)])])
        return result

    def inspect(self,s,texts,logs):
        plans = {} if eager(s) else {n:outline(n) for n in NAMES[s["case"]]}
        lines = logs[REVIEW].splitlines()
        same(lines,[json.dumps(v,sort_keys=True,separators=(",",":")) for v in plans.values()],"actual instruction preview")
        logs[REVIEW] = ""
        return dict(instructions=plans,count=sum(map(len,plans.values())),
                    manual=sum(int(i["manual"]) for q in plans.values() for i in q),
                    undoSites=[reference(s,n) for n in NAMES[s["case"]]])

    def charges(self,s):
        return {"instructions":[INPUT],"reconstruction":[FW+"Reconstruction",REVIEW],
                "proof-nodes":["RecipeFacts",INPUT]}


runner=Plan()
project,sources=runner.project,runner.sources
bind,approved=runner.bind,runner.approved
produce,check=runner.produce,runner.check
