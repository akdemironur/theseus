"""Projected common-tail alternatives. Each open result feeds a selected installed proof."""
from pathlib import Path
import re
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import b1_normalize as norm
import b1_projection as p
from b1_projection import ROOT, BASE, same, need, n
from b1_cleanup import names, prints, read_prints, substitute

SELF = BASE+"b1_join.py"
SITES = ["iterator","owner-gate"]
ARMS = ["normalized-direct","named-tail","typed-join"]
MEASURED, LINK, WITNESS, REVIEW, AUDIT = "JoinInput JoinInstall JoinReach JoinReject JoinCheck".split()
MINI = "Theseus.Library.Mini."
UNIQUE = "Theseus.Library.Unique."
AUTO = "Theseus.Framework.Automatic."
PACKET = "Theseus.Framework.Join."
RULE = "Theseus.Logic.Indexed.Rule."
IT, G = "IteratorJoin.", "GateJoin."
SIZE = MINI+"Caller.Observation.size"
MOVES = IT+"Observed."
FRONT = "GuardMoveInput"
HEADER = "examples/library/unique_int.hpp"
NATIVE = dict(definition="Campaign.program",files=["tests/framework/guarded_move.cpp",HEADER],
              flags=["--link",HEADER,"--include",".","--declarations"])
UNITS = {MINI+"Program":["examples/library/vector.cpp","examples/library/mini_vector.hpp"],
         MINI+"Library":["examples/library/mini_vector.hpp"],UNIQUE+"Library":[HEADER]}
PINS = {
    "lean-toolchain":"8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205",
    "Theseus/Semantics.lean":"6b08141f8dcf599616df3b299cb71bec5182b2ad465ba9ba2c5797fcbfcd3e87",
    "Theseus/Control.lean":"d29f7f0782c971cfa4f575f82927b20e4f689ef64954e60bb7cb19f5f2feac34",
    "Theseus/Framework/Join.lean":"dfa78835078424d704509bea4ac6fdb66475d35e1b18d0dcea4966235fee2d9a",
    "Theseus/Framework/Normalize.lean":"8137b47e5bfe7803496e518e235c10f1a18b8a5d0176114c192af69a3618b931",
    "Theseus/Framework/Automatic/Gate.lean":"b090de73f091377ed90923157d8a367890e30bf5fa437e442ed8e43b043c6203",
    "Theseus/Framework/Automatic/Read.lean":"48523c4561cbac33e5df24b8fff21d0938501cdab848fede40c21863f1aac5fc",
    "Theseus/Framework/Automatic/Ledger.lean":"a16df47fd1438f015f8955113977a0335ce260271fb974e42f7bc61166fc6423",
    "Theseus/Framework/Automatic/Mode.lean":"f52f4cb9cf10defc330345132d19bddffd9d1a5bfa5947349d50ea690caf7ffc",
    "Theseus/Logic/IndexedLoop.lean":"a34dc1f8d91f4353ab62b829fa5d2dcab1ad0acdb63935e451382fa5bbbe991b",
    "Theseus/Logic/IndexedRules.lean":"cfa2fb01cad272fc410eb303ad2ab93afd63b5495ed310093a8865671ca825b2",
    "Theseus/Applications/OwnerRegistration.lean":"4f597c6bbdf7c31fb1fa2e5f3a4826a4affb2eaa86f5d0f58b747fddf89ecdea",
    "Theseus/Applications/Owner.lean":"2c73c0d53279c1114381ee634b83ae598963030d18547fdd0a5d8610d58a2923",
    "Theseus/Library/Unique/Library.lean":"36d9a314e7adeea8864cba5d1720e43eac218809c885136bfa54eb6c3edd10a1",
    "Theseus/Library/Unique/EventWitness.lean":"692802c335f796f33825b36d0cfb59bff479a89f0d9468d01fe16c11cebed76d",
    "Theseus/Inputs/Mini.lean":"fd2d046816f76333b6af4f4cb9526710ec4430ccf8831df0599edc6050f72ffd",
    "Theseus/Library/Mini/Library.lean":"13af97f556f4fbca4a2d398cd9ce9fb188407881bc9486ff18c84fecbc4a1587",
    "Theseus/Library/Mini/Program.lean":"fd29971e8adfccd69d2023336c077f9fea8a6e8ef7f6728483a47d2787f21615",
    "Theseus/Library/Mini/Implementation.lean":"d00303b13b3e93f4c9680645640926100cb5acb2a64fc2af4ef9c0487071392f",
    "Theseus/Library/Mini/Links.lean":"1fc841d41ab36e280754d3c3aae856d412720198d2a8c7c6ebb3d78d41e994fe",
    "Theseus/Library/Mini/ClientObserve.lean":"22ee067b399b3b4ca22f421cd9e3ce5be9dcfa3eb47c55e6b85583d8cb2c3c4b",
    "tests/framework/guarded_move.cpp":"aac391a2061ef47a009866d8830dca0718679165f38784eb8b4c37742bd9247c",
    "examples/library/unique_int.hpp":"80a5479fafddb0107247865809ce341c75d1fde2ca01c2974fd043de2b7c5323",
    "tests/framework/KernelDeps.lean":"2126b4370cf28df9d644611e99b190fb9250b6c81287a93a24c0bc2894d912f5",
    "tests/framework/AuditModules.lean":"2c5c977158c99b78c82f1d2cc48ad0e83f35af8a19ecd3a6b7b01e4fd7edfb95",
    "tests/framework/AuditParts.lean":"3f0e8db30ac4bdbf8bde23ac7e8c34742164ed971a6b37b1982ec9aa1e679e74",
    "tests/framework/invoke/Check.lean":"4622f7435258d33d016fbebfec9b18bbe9f444476be51f0ed50f557d296552d3",
    "tests/framework/plan/MixOwnerControls.lean":"b0c3150a2bfc89001cb658c20595b41af00344806c547a900e35b3e1aa62f3b6",
    "tests/framework/plan/MixIteratorAudit.lean":"e896c47c42a13e8edac7be9a4148db8ac1481654b05f568817efa1f376b7c5c6",
    "tests/framework/plan/JoinClosure.lean":"6e6581af65fd828ea24f562ed6d2c616def2f959b4623425168614906849201e",
    "tests/framework/plan/JoinControls.lean":"e50c91909f8d495b582f219f247823238ed2e7a7f115f1ba8fab3e44346f15b5",
    "tests/framework/plan/JoinDeps.lean":"196621be8b48e0c4d50bdbf01e0284a049149e6870233e7f1ac8a190a6b3af5a",
    "tests/framework/plan/JoinGate.lean":"952aea4572cd64ab034bd7bfc63ac6f81eecfa14381f81d7e13e628c275492e9",
    "tests/framework/plan/JoinIterator.lean":"761b8329eb2061fe5e9ffb98a2e21ef15a76a3aed9d2b49ead6fe44f35bafe15",
    "tests/framework/plan/JoinIteratorCompare.lean":"2bec208c9b0b2d8913def51af5711f282d8295a1236ea699790cdcbc21f77d83",
    "tests/framework/plan/JoinIteratorControls.lean":"2647cb81193aba45b6c31dc0b289d505cffc3cc3a77b75b11731b75cf3711d5d",
    "tests/framework/plan/JoinIteratorLink.lean":"c61f08ed635edf984e7c4b04be7057a677f1ed86497ec471b21fb4813f9e67ab",
    "tests/framework/plan/JoinOwner.lean":"24ad9b2b7041c2a421b7889e1443e534ae1cddf1d00a22205fb4a2cbac4a8cde",
    "tests/framework/plan/JoinOwnerCompare.lean":"9d3e28521eaebee2d521c0c1898cac340a92d921623f2cf97e285202da850492",
    "tests/framework/plan/JoinOwnerLink.lean":"b9bcb0cdb5770f32a135ba3ddbb191999ee972b60883a21e9eab01c3299da38b",
    "tests/framework/plan/JoinOwnerWitness.lean":"f94bb467855402fa666b25a9d6df7baf98812e3b0999dd7e84dfa9ce6e05fe75",
    "tests/framework/plan/JoinSaved.lean":"014fe2a7a2623fa7981572c63bfb8d92f12b0125c9c0f23cb077ba316744eabd",
    "verification/deterministic/b1_cleanup.py":"0c951d8a8c5c2f8ce193b10633c92a866f6f3e634e3b01b254343adbe671f837",
}


def code(name,*spans):
    return norm.extract(PINS,name,*spans)


def choice(s):
    need(s["case"] in SITES and s["arm"] in ARMS,"join selection")
    return s["case"]=="iterator",ARMS.index(s["arm"])


def endpoints(s):
    iterator,i = choice(s)
    if iterator:
        return dict(join=IT+("direct","named","joined")[i],indexed=[IT+"kept",IT+"grown"],
                    operation=IT+"withSaved",link=[IT+"linked",IT+"linkedSaved"])
    return dict(join=(AUTO+"Expression.gate",G+"namedGate",G+"gate")[i],
                indexed=(AUTO+"Expression.binary",G+"namedTail",G+"observe")[i],
                operation=G+("normalized","named","client")[i],link=[G+"verified"])


def controls(s):
    iterator,_ = choice(s)
    if iterator:
        return {"proof:changed-history":IT+"noStaleWord","proof:missing-order":IT+"reserveOrder",
                "proof:lost-frame":IT+"framed","proof:handler-mismatch":IT+"handlerMismatch",
                "proof:dereference-after-invalidation":MOVES+"noDereference"}
    return {"proof:changed-history":G+"noStaleWord","proof:missing-order":G+"rejectLostOrder",
            "proof:lost-frame":G+"framed","proof:handler-mismatch":G+"handlerMismatch"}


def roots(s):
    iterator,_ = choice(s)
    e = endpoints(s)
    return [e["join"],e["operation"]] if iterator else [e["operation"]]


def reports(s):
    iterator,_ = choice(s)
    e = endpoints(s)
    if iterator:
        c = [IT+x for x in ("noStaleWord","noRaisedArm","handlerMismatch","framed","reserveOrder")]
        c += [MOVES+x for x in ("costed","preserved","expired","noDereference","sameSlot",
                                "noLostAlternative","noSilentPublication","wrongIndex")]
        return {LINK:e["link"],REVIEW:c}
    c = [G+x for x in ("missingOrder","rejectLostOrder","noChargedSkip","noStaleWord","framed","handlerMismatch")]
    return {LINK:[G+"header",*e["link"]],WITNESS:[G+x for x in ("witness","disposal","rejectThree")],REVIEW:c}


def iterator_parts(s):
    _,i = choice(s)
    # The same two reserve edges and hand-back of the saved pointer are real
    # prerequisites in all variants. Direct duplicates observation, named
    # invokes readSize twice, split invokes readSize once under the packet.
    name = endpoints(s)["join"].split(".")[-1]
    return [
        ("context",("import Theseus.Framework.Normalize\n" if i==0 else "")+
         code("JoinIterator",(1,64))),
        ("site",code("JoinIterator",(65,83))),
        ("edges",code("JoinIterator",(84,145))),
        ("observation",code("JoinIterator",(146,159))),
        ("tail",code("JoinIterator",(160,187)) if i else ""),
        ("reconstruction",code("JoinIterator",(188,192)) if i==2 else
         code("JoinIteratorCompare",(35,90) if i==0 else (14,34))),
        ("saved",code("JoinIterator",(194,194))+"end\n"+
         code("JoinIteratorControls",(3,39),(67,67))+
         substitute(code("JoinSaved",(5,60),(62,62)),("(joined (γ:=","("+name+" (γ:="))+"end\n")]


def owner_parts(s):
    _,i = choice(s)
    header = "import GuardMoveInput\nimport Theseus.Applications.OwnerRegistration\n"
    if i==0:
        header += "import Theseus.Framework.Normalize\n"
    if i==2:
        header += code("JoinGate",(1,2))
    out = [("context",header+code("JoinOwnerCompare",(4,12)))]
    if i==2:
        out += [("site",code("JoinGate",(17,27))),("edges",code("JoinGate",(28,52))),
                ("tail",code("JoinGate",(53,82))),("reconstruction",code("JoinGate",(83,113)))]
    if i==1:
        out += [("tail",code("JoinGate",(53,56))+code("JoinOwnerCompare",(13,36))),
                ("reconstruction",code("JoinOwnerCompare",(37,60)))]
    body = (code("JoinOwner",(13,16)) if i==2 else
            code("JoinOwnerCompare",(65,67) if i==0 else (61,64)))
    out.append(("caller",body+"end GateJoin\nend\n"))
    return out


def parts(s):
    return (iterator_parts(s) if choice(s)[0] else owner_parts(s))+[("reports",prints(roots(s)))]


def install(s):
    iterator,_ = choice(s)
    e = endpoints(s)
    if iterator:
        link = substitute(code("JoinIteratorLink",(2,22),(25,25)),
                          ("joined (implementation",e["join"].split(".")[-1]+" (implementation"))
    else:
        link = substitute(code("JoinOwnerLink",(2,12),(14,14)),
                          ("(client (Applications.","("+e["operation"].split(".")[-1]+" (Applications."))
    return "import JoinInput\n"+link


def iterator_controls(s):
    name = endpoints(s)["join"].split(".")[-1]
    observed = code("JoinIteratorControls",(3,10),(40,65),(67,67))
    framed = substitute(code("JoinControls",(24,64)),("proof := joined ","proof := "+name+" "))
    # The method receiver is pinned first. Removing that legal order is
    # unsound, as is replacing it with a hypothetical argument-first call.
    return "import JoinInstall\n\n"+observed+framed+"""
theorem reserveOrder (a : Input) (k : Code) (vs : Stack) :
    let x := Caller.mutable a.id a.atReserve
    let y := Caller.lit a.atArg a.n
    let info := Caller.value .void a.atReserve
    let s := State.live (.eval (.call info reserveName [x,y]) :: common a k) vs a.m
    ArgumentOrder program reserveName [x,y] [x,y].zipIdx ∧
    ¬ArgumentOrder program reserveName [x,y] [(y,1),(x,0)] ∧
    Step program .all s (.live (callCode info reserveName [x,y].zipIdx ++ common a k) vs a.m) ∧
    CoreLife.outgoing program s ≠ [] := by
  intro x y info s
  have path : Step program .all s
      (.live (callCode info reserveName [x,y].zipIdx ++ common a k) vs a.m) := Step.call
  refine ⟨⟨.refl _,fun _ => rfl⟩,?_,path,?_⟩
  · intro wrong
    have head : some ((y,1) : Expr × Nat) = some (x,0) := wrong.2 rfl
    exact Nat.succ_ne_zero 0 (congrArg Prod.snd (Option.some.inj head))
  · have h := CoreLife.mem_outgoing.mpr path
    intro empty
    rw [empty] at h
    cases h

end IteratorJoin
"""


def owner_controls(s):
    i = choice(s)[1]
    selected = ("Automatic.Expression.gate (i:=h) stop (read.binary null orders operation) right",
                "namedGate (h:=h) stop read null orders operation right",
                "gate (h:=h) stop read null orders operation right")[i]
    # Keep the controls at the actual ledger rule, with Frame and ordinary
    # continuation hypotheses. Show the complete checked framing in every arm.
    return ("import JoinInstall\nimport JoinReach\n\n"+code("JoinControls",(4,22))+
            code("JoinOwnerCompare",(4,12))+code("MixOwnerControls",(7,23))+"""
theorem noStaleWord (out : Memory) (ev : Word) (different : ev ≠ []) :
    result L zs rest (n+(cost+d)) γ (.value z) (.value z) out ev ⊢ ⌜False⌝ := by
  unfold result
  iintro ⟨%facts,-⟩
  ipureintro
  exact different facts.2.1

theorem handlerMismatch (test : Expr) :
    State.live (.eval test :: .barrier :: k) vs m ≠ State.live (.eval test :: k) vs m := by
  intro wrong
  have eq := State.live.inj wrong
  have size := congrArg List.length eq.1
  simp at size

theorem framed (stop : Bool)
    (read : Automatic.Expression L p xs n e v ys cost)
    (null : ∀ m, Eval p r m w m)
    (orders : incoming p i "!=" e r = both i "!=" e r)
    (operation : compute L p ys (n+cost) i "!=" v w (boolean b))
    (right : Right L p ys (n+cost) stop f b z zs d)
    (before : Frame L xs rest n m) (ordinary : Object.Ordinary k) (F : Assertion) :
    let test := Expr.binary h (if stop then "||" else "&&") (.binary i "!=" e r) f
    Rule γ p (.live (.eval test :: k) vs m) m iprop(L.resources γ xs ∗ F) k vs
      (fun x out ev => iprop(result L zs rest (n+(cost+d)) γ (.value z) x out ev ∗ F)) := by
  intro test
  have step : Automatic.Expression L p xs n test z zs (cost+d) :=
    """+selected+"""
  have proof := step γ k vs before ordinary
  fail_if_success exact proof
  fail_if_success
    have bad : Rule γ p (.live (.eval test :: k) vs m) m (L.resources γ xs) k vs
        (fun x out ev => iprop(result L zs rest (n+(cost+d)) γ (.value z) x out ev ∗ F)) := proof
  fail_if_success
    have bad : Rule γ p (.live (.eval test :: .barrier :: k) vs m) m (L.resources γ xs)
        (.barrier :: k) vs (result L zs rest (n+(cost+d)) γ (.value z)) := proof
  exact proof.frame F

end GateJoin
end
""")


def sections(s):
    iterator,_ = choice(s)
    t = {MEASURED:"".join(text for _,text in parts(s)),LINK:install(s)}
    if iterator:
        t[REVIEW] = iterator_controls(s)
    else:
        t[WITNESS] = "import GuardMoveInput\nimport Theseus.Logic.WP\n"+code("JoinOwnerWitness",(2,23),(25,25))
        t[REVIEW] = owner_controls(s)
    for m,decls in reports(s).items():
        t[m] += "\n"+prints(decls)
    return t


def targets(s):
    e = endpoints(s)
    if choice(s)[0]:
        ctx = """open Theseus Logic Logic.Indexed Library Library.Mini Iris Iris.BI IteratorJoin
local bi (IProp CppGF)"""
        first = "∀ {c : Caller.Views} {p : Program} "
        site = "{a : IteratorJoin.Input} {k : Code} {vs : Stack} {γ : GName}"
        saved = " {ptr : Caller.Saved} {name : String} {i : Nat} {x : Item}"
        args = ", Caller.Spec p c → Assumptions c a k → "
        closed = ", Assumptions views a k → "
        extra = "Saved a ptr name i x → "
        goal = "Rule γ p (input a k vs) a.m (own c γ a) k vs (result c γ a)"
        full = ("Rule γ p (input a k vs) a.m iprop(own c γ a ∗ ptr.rights γ) k vs "
                "(savedResult c γ a ptr name i x)")
        def link(goal):
            return goal.replace("γ p (","γ program (").replace(" c γ a"," views γ a")
        return ctx,{e["join"]:first+site+args+goal,
                    e["operation"]:first+site+saved+args+extra+full,
                    IT+"linked":"∀ "+site+closed+link(goal),
                    IT+"linkedSaved":"∀ "+site+saved+closed+extra+link(full)}
    ctx = "open Theseus Library.Unique Framework.Automatic Campaign"
    return ctx,{e["operation"]:"∀ {V : View}, Spec program V → Complete program 27",
                G+"header":"Header.Linked library program",
                G+"verified":"Logic.VerifiedMain program (· = 27) (fun _ => False)",
                G+"witness":"OutcomeOf program (.normal 27)",
                G+"rejectThree":"¬ Logic.VerifiedMain program (· = 3) (fun _ => False)"}


def usage(s):
    e = endpoints(s)
    iterator,i = choice(s)
    if iterator:
        return {IT+"grown":1,IT+"kept":1,IT+"readSize":(0,2,1)[i],SIZE:2 if not i else 0}
    return {e["join"]:2,AUTO+"Right.short":1,AUTO+"Right.more":1}


def markers(s):
    return ["matched "+k for k in targets(s)[1]]+["checked join "+s["case"]+" "+s["arm"]]


def obligations(s):
    iterator,i = choice(s)
    ep = endpoints(s)
    block = ["MixOwner","IteratorJoin.Mix","Theseus.Framework.Normalize"]
    packets = [PACKET+"bind",PACKET+"Edge.inject",PACKET+("split" if iterator else "fork")]
    if iterator:
        private = [MINI+"implementation",MINI+"linked",MINI+"concrete"]
        required = [IT+x for x in ("grown","kept","invoke")]+[SIZE,"Theseus.Logic.Indexed.wp_call2"]
        block += [IT+x for j,x in enumerate(("direct","named","joined")) if j!=i]
        (required if i else block).append(IT+"readSize")
        carry = [IT+"withSaved",RULE+"frame"]+[MOVES+x for x in (
            "sameSlot","preserved","expired","noDereference")]
        installed = private[:2]
    else:
        private = ["Theseus.Applications.Owner.implementation"]
        required = ["Campaign.program",AUTO+"Right.short",AUTO+"Right.more",AUTO+"Run.inner",AUTO+"Run.branch",
                    "Theseus.Applications.Owning.get","Theseus.Applications.Owning.move","Theseus.Applications.Owning.cleanup"]
        block += [G+x for j,x in enumerate(("normalized","named","client")) if j!=i]+[G+"direct"]
        for j,methods in enumerate(([AUTO+"Expression.gate"],[G+"namedGate",G+"namedTail"],
                                   [G+"gate",G+"tail",G+"observe"])):
            (required if j==i else block).extend(methods)
        required += [AUTO+"Expression.binary"] if i!=2 else ["Theseus.Logic.wp_next"]
        carry,installed = [],private+[G+"header"]
    (required if i==2 else block).extend(packets)
    return dict(negative=block,private=private,needed=required,saved=carry,installed=installed)


def audit(s):
    iterator,_ = choice(s)
    e,a = endpoints(s),obligations(s)
    admission = "IteratorJoin" if iterator else "GateJoin"
    selected = e["join"] if iterator else e["operation"]
    calls = ",".join(f"(`{key},{n})" for key,n in usage(s).items())
    check = ("""import JoinReject
import tests.framework.AuditParts
import tests.framework.invoke.Check

"""+norm.expect(*targets(s))+"""namespace JoinCheck
open Lean Theseus Tests

"""+code("MixIteratorAudit",(42,49))+f"""
set_option maxHeartbeats 18000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let .thmInfo proof ← getConstInfo ``{selected} | throwError "missing selected proof"
  let some origin := env.getModuleIdxFor? proof.name | throwError "missing owner"
  unless env.header.moduleNames[origin.toNat]! == `JoinInput do throwError "foreign proof"
  for (key,n) in [{calls}] do
    unless count key proof.value == n do throwError "unexpected multiplicity at {{key}}"
  let banned := {names(a["negative"],"`")} ++ [`Theseus.initial_sound,`GateJoin.witness,`GateJoin.disposal]
  let hidden := {names(a["private"])}
  let needed := {names(a["needed"])}
  checkPass env [proof.name] (hidden ++ banned) needed
  checkParts env [`JoinInput] (hidden ++ banned) [proof.name,``{e["operation"]}]
  checkParts env [`JoinInstall] banned {names(e["link"])}
  checkParts env [`JoinReject] banned {names([r for r in reports(s)[REVIEW] if r not in a["saved"]])}
  checkPass env [``{admission}.framed] banned [``{RULE}frame,``{e["join"]}]
""")
    if iterator:
        check += f"""  let saved := {names(a["saved"])}
  checkPass env [``IteratorJoin.withSaved] (hidden ++ banned) (proof.name :: saved ++ needed)
  checkPass env [``IteratorJoin.linked] banned (proof.name :: {names(a["installed"])} ++ needed)
  checkPass env [``IteratorJoin.linkedSaved] banned (proof.name :: {names(a["installed"])} ++ saved ++ needed)
"""
    else:
        check += f"""  checkPass env [``GateJoin.verified] banned (proof.name :: {names(a["installed"])} ++ needed)
  checkParts env [`JoinReach] (hidden ++ [proof.name,``GateJoin.verified])
    [``GateJoin.witness,``GateJoin.disposal,``GateJoin.rejectThree,``Campaign.program,
     ``Library.Unique.Events.moved_witness,``initial_sound]
"""
    return check+f'''  logInfo "{markers(s)[-1]}"

end JoinCheck
'''


def support():
    norm.reviewed(PINS)
    same(str(Path(norm.__file__).resolve()),str(Path(__file__).resolve().with_name("b1_normalize.py")),
         "shared reader shadowing")
    graph,native = p.support("growth","matching","normalize")
    c = p.catalog
    active = set()
    refresh = {MINI+"Implementation",MINI+"Links","Theseus.Applications.Owner",UNIQUE+"EventWitness",
               "Theseus.Framework.Join"}
    def visit(m):
        if m.partition(".")[0] in c.EXTERNAL:
            return
        if m in graph:
            if m in refresh:
                graph[m] = dict(graph[m],compile=True)
            return
        need(m not in active and m.startswith("Theseus."),"unexpected dependency "+m)
        active.add(m)
        base,path = c.source(m)
        imports = c.imports(m,path)
        for dep in imports:
            visit(dep)
        local = m in refresh or any(graph.get(x,{}).get("compile") for x in imports)
        graph[m] = dict(base=base,path=path,imports=imports,compile=local)
        active.remove(m)
    for m in [*sorted(refresh),"Theseus.Declarations","Theseus.Applications.OwnerRegistration"]:
        visit(m)
    need(not native and FRONT not in graph,"unrelated program")
    graph[FRONT] = dict(base="@translations",path=FRONT+".lean",imports=["Theseus.Declarations"],compile=True)
    native[FRONT] = NATIVE
    return graph,native


def boundaries(s,case,texts):
    iterator,i = choice(s)
    g,order = case["graph"],case["order"]
    need(not any(m.startswith(("MixOwner","MixIterator","Join")) and m not in texts for m in g),
         "prior result imported")
    first = p.links.restrict(MEASURED,g,case["native"])
    active = set(first["graph"])
    same(first["order"],order[:len(first["order"])],"open client before installation")
    same(sorted(active&texts.keys()),[MEASURED],"control visible before application")
    need(not ({MINI+"Links",MINI+"Implementation","Theseus.Applications.Owner",UNIQUE+"EventWitness"}&active),
         "implementation or witness in client")
    same("Theseus.Framework.Normalize" in active,i==0,"wrong term-sharing import")
    same("Theseus.Framework.Join" in active,iterator or i==2,"wrong join import")
    same(case["native"],{} if iterator else {FRONT:NATIVE},"native unit identity")
    same(sorted(set(UNITS)&set(g)),[MINI+"Library",MINI+"Program"] if iterator else [UNIQUE+"Library"],
         "unmatched linked units")
    body = texts[MEASURED]
    same(body.count("cpp_share_terms =>"),int(i==0),"wrong term-sharing mode")
    selected = endpoints(s)["join" if iterator else "operation"].split(".")[-1]
    candidates = ["direct","named","joined"] if iterator else ["direct","normalized","named","client"]
    same([v for v in candidates if re.search(r"^theorem "+v+r" ",body,re.M)],[selected],"crossed operation")
    if iterator:
        same("theorem readSize " in body,i!=0,"unselected iterator tail")
        same("Join.split " in body,i==2,"inactive packet")
        same(texts[LINK].count(selected+" (implementation"),1,"iterator installation")
        need("("+selected+" (γ:=" in body,"saved pointer bypass")
        need(not ({MINI+"Library",MINI+"Program"}&active),"Mini translation before installation")
    else:
        same("theorem namedGate " in body,i==1,"named tail mix")
        same("Join.fork " in body,i==2,"inactive packet")
        same(texts[LINK].count("("+selected+" (Applications.Owner.implementation"),1,"owner installation")
        same(g[WITNESS]["imports"],[FRONT,"Theseus.Logic.WP","Theseus.Library.Execution",UNIQUE+"EventWitness"],
             "witness independence")
        need(not ({MEASURED,LINK,REVIEW,"Theseus.Applications.Owner"}&
             p.links.restrict(WITNESS,g,case["native"])["graph"].keys()),"proof used by witness")
        need(FRONT in active and order.index(LINK)<order.index(WITNESS),"witness or native order")


class Join(p.Adapter):
    ROW = "join"
    POLICY = "e845a5b779117f61ec0684d44573b07c1c6383bc1493784313e226ad62a5922f"
    SELF,SITES,ARMS,MEASURED,AUDIT = SELF,SITES,ARMS,MEASURED,AUDIT
    endpoints,controls,support = staticmethod(endpoints),staticmethod(controls),staticmethod(support)

    def design(self,folder,slot,deps):
        texts = dict(sections(slot),JoinCheck=audit(slot))
        case = p.graph(folder,texts,deps,AUDIT)
        boundaries(slot,case,texts)
        return texts,case

    def inputs(self,case,slot,texts):
        return {norm.SELF,*PINS}|norm.native_files(case,UNITS)

    def reports(self,case,slot,texts,logs):
        same(list(logs),case["order"],"join module order")
        return self.projected(slot,texts,{m:logs[m] for m in texts})

    def projected(self,slot,texts,logs):
        same(list(logs),list(texts),"projection scope")
        modes = [(roots(slot)[0],True)] if choice(slot)[1]==0 else []
        main = norm.observations(logs[MEASURED],modes,roots(slot))
        other = {m:read_prints(logs[m],rs) for m,rs in reports(slot).items()}
        # The former combined closure could report duplicate equations.
        # These graphs never import the other application.
        same(logs[AUDIT].splitlines(),markers(slot),"join types, multiplicities and dependencies")
        return dict(measured=main,downstream=other,checks=markers(slot),
                    types=targets(slot)[1],checkedCalls=usage(slot))

    def prices(self,case,slot,texts,raw):
        bill = p.partition(case,texts,MEASURED,raw,PINS,norm.native_files(case,UNITS))
        norm.charge(bill,parts(slot))
        e = endpoints(slot)
        iterator,i = choice(slot)
        bill["evidence"] = {
            "packets":([PACKET+"Site.packet",PACKET+"bind",PACKET+"Edge.inject"] if i==2 else []),
            "state-injections":(e["indexed"] if iterator else [e["indexed"]]),
            "tail-lemma":([IT+"readSize"] if iterator and i else [G+("namedTail" if i==1 else "tail")]
                          if i else [])}
        return bill


runner = Join()
project,sources = runner.project,runner.sources
bind,approved = runner.bind,runner.approved
produce,check = runner.produce,runner.check
