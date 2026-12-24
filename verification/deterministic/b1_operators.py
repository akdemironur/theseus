"""Isolate the cost of supplying the two iterator dictionaries at the same client cuts."""
from pathlib import Path
import b1_algorithm as a
import b1_projected_laws as law
from b1_projection import BASE, ROOT, same, need
from b1_algorithm import S, C, SEEK, CHECKED, COUNT, INPUT, LINK, AUDIT, CONTROL

SELF = BASE+"b1_operators.py"
MANUAL,DICT = "manual","dictionary"
SOURCES = {"Raw":"Theseus/Applications/Seek/PointerOps.lean",
           "Objects":"Theseus/Applications/Seek/CursorOps.lean"}
PINS = {
    **a.PINS,
    SOURCES["Raw"]:"82239372e52f4615c70265d91e57af864f3a388bf2760111c61afd12ada352c0",
    SOURCES["Objects"]:"3d56af3e77dbacdca77dce74c044ff16bf6f5c11ad8329b9eddb6b6d626f6d34",
    a.Algorithm.SELF:"4aad42ce7f2910356b722eb68570f83588c8867f674671db892e1c49b832ef4e",
    law.SELF:"c38e12147a330f42717275e3d2c6fb6da4a0612fdb9d58e78a6ef83a1286de30",
}


def operator_path(ns,manual):
    src = law.read(PINS,SOURCES[ns])
    head = law.chunk(src,"namespace "+SEEK+ns,"  {δ : Symbols}") + "  {δ : Symbols} {order : List Nat} {stack : Stack} {xs : List Int}\n\n"
    tail = law.chunk(src,"theorem dispatch ","end "+SEEK+ns)
    tail = law.unique(tail,"theorem dispatch ","theorem viaOperators ")
    proof = ""
    if manual:
        proof = law.unique(law.chunk(src,"theorem dictionary ","theorem dispatch "),
                           "theorem dictionary ","theorem projectedDictionary ")
        tail = law.unique(tail,"((dictionary ","((projectedDictionary ")
    return {ns+"Context":head,ns+"Operations":proof,ns+"Use":tail+"end "+SEEK+ns+"\n\n"}


def search(manual):
    # Hold schema selection and the physical dispatch proof fixed across both routes.
    base = a.search(a.DIRECT)
    imports,rest = base["setup"].split("namespace ",1)
    call = base["operation"]
    for ns in SOURCES:
        call = law.unique(call,ns+".dispatch",ns+".viaOperators")
    return dict(imports=imports,**operator_path("Raw",manual),**operator_path("Objects",manual),
                setup="namespace "+rest,operation=call,close=base["close"])


def count(manual):
    result = a.count(a.MANUAL)
    if not manual:
        # The same polymorphic Accepted fact. Change only how Operations is obtained.
        result["operatorLaws"]=""
        result["operation"]=law.unique(result["operation"],"(laws ok).generic ok","ok.provider.generic ok")
    return result


NEGATIVE = """
namespace Theseus.Tests.TrialSearch
open Framework Library.Search SeekSchema.Controls

def switchRead : Expr → Expr
  | .call i _ args => .call i Selection.uint4.template.opRead args
  | e => e

theorem wrongOverload : ¬ Algorithm.Checked library
    (changed {readHole with term := switchRead readHole.term}) := by
  apply wrongAt
  intro eq
  have clash := congrArg (fun z => match z with
    | some (.expr (.call _ name _)) => name
    | _ => "") eq
  change Selection.int4.template.opRead = Selection.uint4.template.opRead at clash
  exact (by decide : Selection.int4.template.opRead ≠ Selection.uint4.template.opRead) clash

def lhs : Expr := match testHole.term with
  | .binary _ _ a _ => a
  | e => e
def rhs : Expr := match testHole.term with
  | .binary _ _ _ b => b
  | e => e

theorem orders (m : Memory) (k : Code) (vs : Stack) :
    CoreLife.outgoing library (.live (.eval testHole.term :: k) vs m) =
    [.live (.eval lhs :: .eval rhs :: .binary testHole.term.info "!=" false :: k) vs m,
     .live (.eval rhs :: .eval lhs :: .binary testHole.term.info "!=" true :: k) vs m] := rfl

theorem missingOrder (m : Memory) (k : Code) (vs : Stack) :
    CoreLife.outgoing library (.live (.eval testHole.term :: k) vs m) ≠
    [.live (.eval lhs :: .eval rhs :: .binary testHole.term.info "!=" false :: k) vs m] := by
  rw [orders]
  intro bad
  exact (by decide : 2 ≠ 1) (congrArg List.length bad)
end Theseus.Tests.TrialSearch
"""


def dictionary(ns,arm):
    return SEEK+ns+(".projectedDictionary" if arm==MANUAL else ".dictionary")


class Operators(a.Algorithm):
    ROW,SELF,PINS = "operators",SELF,PINS
    ARMS = [MANUAL,DICT]
    POLICY = "0d868732222f19ebb91d98c070c59bafe6c6cc681c6c5ae23c013669b7a0d58b"

    def support(self):
        graph,native = super().support()
        law.add(graph,"Theseus.CoreRules")
        return graph,native

    def archives(self,site):
        return super().archives(site) | (set(SOURCES.values()) if site=="search" else set())

    def inputs(self,case,slot,texts):
        same(str(Path(a.__file__).resolve()),str(ROOT/a.Algorithm.SELF),"algorithm generation")
        for f in (a.Algorithm.SELF,law.SELF):
            law.read(PINS,f)
        return super().inputs(case,slot,texts)|{a.Algorithm.SELF}

    def sections(self,site,arm):
        need(site in self.SITES and arm in self.ARMS,"unsupported operator comparison")
        return (search if site=="search" else count)(arm==MANUAL)

    def endpoints(self,slot):
        arm = slot["arm"]
        is_search = slot["case"]=="search"
        old = a.assign.endpoints(dict(case=slot["case"],arm=a.DIRECT))
        if is_search:
            laws = [dictionary(ns,arm) for ns in SOURCES]
            realization = [SEEK+ns+".viaOperators" for ns in SOURCES]+old["realization"]
        else:
            laws = [C+"laws" if arm==MANUAL else COUNT+"Accepted.provider"]
            realization = [C+"chosen",C+"realize"]
        return dict(law=laws,algorithm=old["algorithm"],realization=realization,
                    operation=old["operation"],link=old["link"])

    def controls(self,slot):
        search = slot["case"]=="search"
        prefix = S if search else a.TESTS+"CountControls."
        return {"selection:wrong-overload":[prefix+"wrongOverload"],
                "proof:missing-order":[prefix+"orders",prefix+"missingOrder"],
                "proof:changed-conversion":[CHECKED+"Controls.resultChanged" if search else prefix+"conversion"]}

    def body(self,site,arm):
        slot=dict(case=site,arm=arm)
        src="".join(self.sections(site,arm).values())
        if site=="search":
            link=a.client()
            ctrl="import Theseus.CoreRules\n"+a.outcomes()+NEGATIVE
        else:
            link=a.stack(a.MANUAL if arm==MANUAL else DICT)
            ctrl="import AlgorithmLink\nimport CountControls\nimport CountCallSelection\n"
        targets = law.flatten(self.endpoints(slot))+law.flatten(self.controls(slot))
        targets += a.assign.endpoints(dict(case=site,arm=a.DIRECT))["witness"]
        return {INPUT:src,LINK:link,CONTROL:ctrl+law.prints(targets)}

    def evidence(self,site,arm):
        slot=dict(case=site,arm=arm)
        ctrl=law.flatten(self.controls(slot))
        base=a.assign.endpoints(dict(case=site,arm=a.DIRECT))
        if site=="count":
            checks,types,groups = a.count_evidence(a.MANUAL if arm==MANUAL else DICT,ctrl,base)
            if arm==MANUAL:
                types.append((C+"laws",COUNT+"Accepted.provider"))
            return checks,types,groups
        checks,types,groups=a.seek_evidence(a.DIRECT,ctrl,base)
        for ns in SOURCES:
            old = SEEK+ns+".dispatch"
            via = SEEK+ns+".viaOperators"
            wanted = dictionary(ns,arm)
            blocked = dictionary(ns,DICT if arm==MANUAL else MANUAL)
            checks[0][2].remove(old)
            checks[0][2].extend([via,wanted])
            checks[0][1].extend([old,blocked])
            checks.append((via,[old,blocked],[wanted,SEEK+"Operations.traverse"]))
            types.append((via,old))
            if arm==MANUAL:
                types.append((wanted,blocked))
        for ns,name in [("Raw","increment"),("Objects","compare"),("Objects","current"),("Objects","move")]:
            checks[0][2].append(SEEK+ns+"."+name)
        checks[0][2].append(SEEK+"return_value")
        return checks,types,groups


assign=Operators()
project,sources,produce,check=assign.project,assign.sources,assign.produce,assign.check
