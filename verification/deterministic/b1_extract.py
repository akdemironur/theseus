"""Matched acquisition of an integer permission with the original indexed post.

The two registries are different even if the tactic emits the hand-written
combinators. Keep evidence about selection separate from proof dependencies.
"""
import re

import b1_match as m
import b1_projection as p
from b1_projection import ROOT, same, need

TEST = "tests/framework/"
SITES = TEST+"plan/ExtractionSites.lean"
RESOURCE = TEST+"ResourceLaws.lean"
METER = TEST+"planner/GuardAudit.lean"
INPUT, CONTROL, AUDIT = "SplitInput", "SplitControl", "SplitAudit"
NS, NEG = "Theseus.Tests.SplitTrial.", "Theseus.Tests.SplitProbe."
FW = "Theseus.Framework."
LAW, TAKE = FW+"ResourceLaw.", FW+"Take."
PINS = {
    SITES:"e6b66348475b08cd39c1082df2aea87ad8ccc48087c5a0131a9bb535e77cdb8e",
    RESOURCE:"c86c3ec6e997cea7a6abfa216143e5dd985a739ae956560d6d836848aafee192",
    TEST+"KernelDeps.lean":"2126b4370cf28df9d644611e99b190fb9250b6c81287a93a24c0bc2894d912f5",
    TEST+"AuditParts.lean":"3f0e8db30ac4bdbf8bde23ac7e8c34742164ed971a6b37b1982ec9aa1e679e74",
}
BLOCK = ["Theseus.Applications.Spatial", "Theseus.Tests.ResourceLaws", "Theseus.Tests.Extraction",
         "Theseus.Tests.SpatialPlan", "Theseus.Tests.MatchStore", FW+"Separation.Hints",
         LAW+"storeThrough", TAKE+"repeatable", TAKE+"keep"]
CTX = "open Framework Logic Logic.Indexed Library Iris Iris.BI\nlocal bi (IProp CppGF)\n\n"
ROUTE = """theorem route (A F B : Assertion) : Take iprop(A ∗ F ∗ B) B iprop(A ∗ F) := by
"""
MANUAL = ROUTE+"  exact Take.right A (Take.last F (Take.self B))\n\n"


def read(path, pins=PINS):
    if path not in pins:
        return m.checked(path)
    raw = (ROOT/path).read_bytes()
    same(p.cov.digest(raw), pins[path], "extraction template "+path)
    return raw.decode()


def focus(site):
    return m.RECIPES[site][0][0]


def op(site):
    return m.RECIPES[site][1]


def acquire(site, registered=False):
    # Use only the statement of the Take goal. The enclosing store gets
    # this proof as its input, in contrast to the standalone matcher row.
    ty = m.sig(m.store(site,"bounded"),"extract")
    if registered:
        return ty+"  cpp_resources\n  cpp_reserve\n\n"
    rule = "(slice.focus hit)" if site=="borrow" else "Unique.asset.borrow"
    return ty+"  exact (route _ _ _).focus "+rule+"\n\n"


def application(site, setup=None, registered=False):
    ref = read(SITES)
    name = op(site)
    expr = m.theorem(ref,"Routes."+name)
    expr = m.replace(expr,"Routes."+name+" (routes : Routes)",name)
    old = ("((routes.third _ _ _).focus (slice.focus atIndex))" if site=="borrow"
           else "((routes.third _ _ _).focus Unique.asset.borrow)")
    proof = "(extract atIndex)" if site=="borrow" else "(extract (s := s))"
    expr = m.replace(expr,old,proof)
    # The exact surrounding store type is taken independently from Spatial.
    same(m.sig(expr,name),m.sig(m.checked(m.STORE),name),"operation signature")
    start = m.replace(m.sig(expr,name),"theorem "+name,"theorem indexed (K : Code) (vs : Stack)")
    start = m.replace(start,'Expression γ p (.binary i "=" l r) m',
                     'Rule γ p (.live (.eval (.binary i "=" l r) :: K) vs m) m')
    start = m.replace(start,"\n      (fun e out w", " K vs\n      (fun e out w")
    use = name+(" atIndex" if site=="borrow" else "")+" rhs lhs K vs"
    headers = ref[:ref.index("\n\n")]+"\n"
    if setup:
        headers += "import Theseus.Framework.SeparationPlan\n"
    chunks = dict(context=headers+"\nnoncomputable section\nnamespace "+NS[:-1]+"\n"+CTX)
    if setup:
        chunks.update(setup)
    elif not registered:
        chunks["combinators"] = MANUAL
    chunks["parameters"] = m.clip(ref,"variable {γ","theorem Routes.prefixStore")
    if registered:
        chunks["registration"] = ("section\nattribute [local cpp_resource] "+focus(site)+
                                  "\nset_option theseus.traceSpatial true\n\n")
    chunks["take"] = acquire(site,registered)+("end\n\n" if registered else "")
    chunks["restoration"] = m.clip(ref,"theorem putBack","variable {γ")
    chunks["operation"] = expr+"\n"
    chunks["indexed"] = start+"  exact "+use+"\n\n"
    names = ([] if registered else ["route"])+["extract","putBack",name,"indexed"]
    chunks["reports"] = m.prints(names)+"end "+NS[:-1]+"\n"
    return chunks


def registry(site):
    """Two semantically identical local entries. The second hides an opaque dependency."""
    law = focus(site)
    if site=="borrow":
        binders = "{γ : GName} {a : Addr} {g k : Nat} {xs : List Int} {x : Int} (hit : xs[k]? = some x)"
        ty = """slice γ a g xs ⊢ integer γ (advance a k) g x ∗
      ∀ y : Int, integer γ (advance a k) g y -∗ slice γ a g (xs.set k y)"""
        arg = " hit"
    else:
        binders, arg = "{γ : GName} {j : Nat} {x : Int}", ""
        ty = """Unique.asset γ (some (j,x)) ⊢ integer γ ⟨j,0⟩ 0 x ∗
      ∀ y : Int, integer γ ⟨j,0⟩ 0 y -∗ Unique.asset γ (some (j,y))"""
    return f"""opaque forwarded {binders} :
    {ty} := {law}{arg}
theorem indirect {binders} :
    {ty} := forwarded{arg}

section
attribute [local cpp_resource] {law}
attribute [local cpp_resource] indirect
theorem collision {binders} :
    {ty} := by
  cpp_resources
  exact indirect{arg}
end

"""


def control(site):
    ref = read(RESOURCE)
    facts = m.clip(ref,"section\nvariable {A :","theorem sliceReturn")
    start = m.clip(ref,"open Framework","/-- Split")
    names = ["keepOnlyPersistent","openKnown","exclusiveCell","scopedWitness","rejectReuse",
             "forwarded","indirect","collision"]
    return ("import "+INPUT+"\n\nnoncomputable section\nnamespace "+NEG[:-1]+"\n"+start+
            facts+"end\n\n"+registry(site)+m.prints(names)+"end "+NEG[:-1]+"\n")


def rejects(site):
    return [(NEG+"indirect",NEG+"forwarded"),(NEG+"forwarded",focus(site))]


def registry_audit(site):
    return f"""  let ty := (← getConstInfo ``{focus(site)}).type
  for n in [``{NEG}indirect, ``{NEG}forwarded] do
    unless ← Meta.isDefEq ty (← getConstInfo n).type do
      throwError "mismatched provider type {{n}}"
  checkPass env [``{NEG}collision] [] [``{NEG}indirect, ``{NEG}forwarded, ``{focus(site)}]
  checkPass env [``{NEG}openKnown] [] [``Take.openFixed]
  checkPass env [``{NEG}keepOnlyPersistent] [] [``Take.repeatable]
  for (entry,forbidden) in [{",".join("(``"+a+",``"+b+")" for a,b in rejects(site))}] do
    let refused ← try
      checkPass env [entry] [forbidden] []
      pure false
    catch err =>
      unless (← err.toMessageData.toString).contains s!"depends on forbidden {{forbidden}}" do throw err
      pure true
    unless refused do throwError "unexamined provider {{entry}}"
    logInfo m!"rejected {{entry}} via {{forbidden}}"
"""


def syntactic(site, arm):
    out = [(NS+"indexed",NS+op(site)),(NS+op(site),NS+"extract"),
           (NS+op(site),NS+"putBack"),(NS+"extract",focus(site))]
    if arm!="registered":
        out.append((NS+"extract",NS+"route"))
        out.append((NS+"route",FW+"Separation.atTarget" if arm=="checker" else TAKE+"last"))
    return out


def audit(slot, critical, negative, checks):
    site,arm = slot["case"],slot["arm"]
    checker = arm=="checker"
    required = [TAKE+"focus",focus(site),*critical]
    blocked = [*BLOCK,NEG[:-1]]
    if not checker:
        blocked.append(FW+"Separation")
    source = f"""import {CONTROL}
import tests.framework.AuditParts

namespace SplitAudit
open Lean Theseus Tests Framework

"""+m.clip(read(METER),"private def count","private def arms")
    source += "set_option maxHeartbeats 16000000\nrun_meta do\n  let env ← getEnv\n"
    for root,name in syntactic(site,arm):
        source += f"  uses ``{root} [(``{name},1)]\n"
    source += f"""  let blocked := {m.names(blocked)}
  let required := {m.names(required,'``')}
  checkPass env [``{NS}extract] blocked required
  checkPass env [``{NS}indexed] blocked
    (required ++ [``{NS}{op(site)},``{NS}extract,``{NS}putBack,``Take.restore,
      ``ResourceLaw.applyStore,``ResourceLaw.storeChecked,``ResourceLaw.Checked.close,
      ``Take.rule,``Logic.Indexed.Rule.frame,``Logic.Indexed.Expression.assign])
  checkParts env [`{INPUT}] blocked [``{NS}indexed]
  checkParts env [`{CONTROL}] {m.names(BLOCK[:6])} {m.names(negative,'``')}
"""
    return source+checks+f'  logInfo "checked {slot["row"]} {site} {arm}"\nend SplitAudit\n'


def measured_claims(ns, src, log):
    names = re.findall(r"^#print axioms (\S+)$",src,re.M)
    need(names,"missing reports")
    return m.parse(log,[ns+t for t in names])


def support():
    graph, native = p.support("extraction")
    same(native,{},"extraneous native inputs")
    mod = "tests.framework.AuditParts"
    base,path = p.catalog.source(mod)
    graph[mod] = dict(base=base,path=path,compile=True,imports=p.catalog.imports(mod,path))
    return graph,native


class Split(p.Adapter):
    SITES = ["borrow","owned"]
    MEASURED,AUDIT = INPUT,AUDIT
    SELF = p.BASE+"b1_extract.py"
    support = staticmethod(support)

    def design(self,folder,slot,deps):
        chunks,ctrl,critical,checks = self.pieces(slot)
        negative = list(dict.fromkeys(n for names in self.controls(slot).values()
                                      for n in names if n.startswith(NEG)))
        texts = {INPUT:"".join(chunks.values()), CONTROL:ctrl, AUDIT:audit(slot,critical,negative,checks)}
        case = p.graph(folder,texts,deps,AUDIT)
        graph = case["graph"]
        same(case["native"],{},"standalone stores")
        active = p.n.phases.closure(graph,INPUT)
        same(sorted(active.intersection(texts)),[INPUT],"positive proof imports")
        same(FW+"SeparationPlan" in active,slot["arm"]=="checker","checker visibility")
        need(not any(n.startswith(("tests.framework.plan.Extraction","Theseus.Applications."))
                     or n in ("tests.framework.ResourceLaws","tests.framework.SpatialPlan",
                              FW+"SeparationHints") for n in graph),"old extraction or proposal")
        order = p.links.restrict(INPUT,graph,{})["order"]
        same(case["order"][:len(order)],order,"open proof before controls")
        return texts,case

    def inputs(self,case,slot,texts):
        refs = {SITES,METER,m.STORE,TEST+"KernelDeps.lean",TEST+"AuditParts.lean"}
        refs.update(self.refs)
        refs.update(row["path"] for row in case["graph"].values() if row["path"] in m.PINS)
        for path in refs:
            read(path,self.pins)
        return refs|{p.BASE+"b1_match.py",p.BASE+"b1_extract.py"}

    def reports(self,case,slot,texts,logs):
        same(list(logs),case["order"],"ordered imports")
        return self.projected(slot,texts,{m:logs[m] for m in texts})

    def projected(self,slot,texts,logs):
        same(list(logs),list(texts),"projection scope")
        rows,open_claims = measured_claims(NS,texts[INPUT],logs[INPUT])
        controls,negative = measured_claims(NEG,texts[CONTROL],logs[CONTROL])
        result = self.observations(slot,rows,controls)
        lines = logs[AUDIT].splitlines()
        expected = [f"{r} uses {t} 1 times" for r,t in syntactic(slot["case"],slot["arm"])]
        same(lines[:len(expected)],expected,"direct uses")
        tail = self.marks(slot)+[f'checked {self.ROW} {slot["case"]} {slot["arm"]}']
        same(lines[-len(tail):],tail,"control and dependency checks")
        for line in lines[len(expected):-len(tail)]:
            h = re.fullmatch(r"proof occurrence (.+) in (\S+) also resolves in (\S+)",line)
            need(h and h[2] in (INPUT,CONTROL) and h[3]!=h[2],"unexpected audit output")
        return dict(application=open_claims,controls=negative,terms=lines,**result)

    def prices(self,case,slot,texts,raw):
        out = p.partition(case,texts,INPUT,raw,references=self.inputs(case,slot,texts))
        chunks = self.pieces(slot)[0]
        same("".join(chunks.values()),texts[INPUT],"priced application")
        spans = {k:p.n.lex(t,".lean") for k,t in chunks.items()}
        same(sum(spans.values()),out["tokens"]["application"],"application token coverage")
        return dict(out,withinApplication=spans)


class Extract(Split):
    ROW = "extract"
    POLICY = "4896d8fb210d0e5679e3a8e28188bd88c76aef19578f23514cef6c1b4fe0938c"
    ARMS = ["direct","registered"]
    refs,pins = {RESOURCE},PINS

    def endpoints(self,slot):
        site = slot["case"]
        return dict(law=[focus(site),LAW+"storeChecked"],take=[NS+"extract",TAKE+"focus"],
                    indexed=[NS+op(site),NS+"indexed",TAKE+"rule"])

    def controls(self,slot):
        return {k:[NEG+n for n in names.split()] for k,names in [
            ("proof:linear-duplicate","exclusiveCell keepOnlyPersistent"),
            ("proof:escape","scopedWitness openKnown"), ("proof:missing-restore","rejectReuse"),
            ("proof:false-arithmetic","exclusiveCell"), ("selection:competing-provider","collision"),
            ("audit:indirect-registration","indirect"), ("audit:opaque-forwarder","forwarded")]}

    def pieces(self,slot):
        site = slot["case"]
        registered = slot["arm"]=="registered"
        required = [TAKE+"last",TAKE+"right",TAKE+"self"]+([] if registered else [NS+"route"])
        return application(site,registered=registered), control(site), required, registry_audit(site)

    def marks(self,slot):
        return [f"rejected {n} via {b}" for n,b in rejects(slot["case"])]

    def observations(self,slot,rows,controls):
        # Only single-provider *comparison inventories* are admissible.
        # The general planner may choose deterministically from a larger list.
        site = slot["case"]
        need(len(controls)==1 and type(controls[0]) is list and len(controls[0])==2,
             "missing competing registration")
        original,alias = controls[0]
        need(type(original) is dict and type(alias) is dict,"provider metadata")
        m.mode(site,[original])
        same(alias.get("theorem"),NEG+"indirect","wrong alias")
        m.mode(site,[dict(alias,theorem=focus(site))])
        try:
            m.mode(site,controls[0])
        except ValueError as e:
            need("registered rule inventory" in str(e),"other provider failure")
        else:
            raise ValueError("comparison admitted competing providers")
        table,recipe = [],None
        if slot["arm"]=="registered":
            need(len(rows)==2 and type(rows[0]) is list and type(rows[1]) is dict,
                 "positive registration and execution")
            table,recipe = rows
            m.mode(site,table)
            same(table[0]["theorem"],original["theorem"],"competing registration origin")
            root = m.occurrence(NS+"extract")
            used = m.leaf(recipe,root,"bounded",[focus(site)])
            m.stock(root,used,"0.1.1")
            same(recipe["recipe"].get("extract"),TAKE+"focus","exposure with exact frame")
        else:
            same(rows,[],"manual split has no planning")
        return dict(inventory=table,trace=recipe,refused=controls[0])


assign = Extract()
project,sources,produce,check = assign.project,assign.sources,assign.produce,assign.check
