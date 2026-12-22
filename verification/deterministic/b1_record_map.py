"""Identical public A advance and B destructor goals after declaration movement."""
from b1_records import Roles, BASE, D, F, SOURCE, MEASURE, NEG, EDIT, mapped, map_sections, source, prints


def negative(side,shared):
    unit=side.lower()
    dst,op=("ba","advance") if side=="A" else ("ab","destroy")
    selected=f"source{side}"+(".binding" if shared else "")
    absence=("""  have saved := declaration ``Pair.a aOriginal
    (Binding.fresh Pair.a bOriginal.key) (.inr rfl)
  have old := saved.absent rfl""" if shared else
             "  have old := (Binding.fresh Pair.a bOriginal.key).absent rfl")
    code="""import RoleMeasured
namespace ReadRole
open Theseus Theseus.Framework
open ShiftTest (a b advance destroy aOriginal bOriginal)
""" + ("open Theseus.Framework.Dependencies\n" if shared else "")
    code+=f"""
def extra : Program := {{Pair.{unit} with funcs := Pair.{unit}.funcs ++ [{unit}Original.fn]}}

theorem changed :
    extra.funcs.find? (·.name == {unit}Original.key) = some {unit}Original.fn ∧
    ¬Transport.Realization {unit}.action extra Pair.{dst} {op} := by
  refine ⟨rfl,?_⟩
  intro bad
  have mismatch := bad.source.exactRead.trans {selected}.exactRead.symm
  have count := congrArg (fun r => r.functions.length) mismatch
  change 2 = 1 at count
  cases count

theorem absence :
    Pair.a.funcs.find? (·.name == bOriginal.key) = none ∧
    ¬ Binding.Holds Pair.ab (Binding.read Pair.a bOriginal.key) := by
{absence}
  refine ⟨old.1,?_⟩
  intro now
  have wrong := congrArg Option.isSome (now.absent rfl).1
  change true = false at wrong
  cases wrong
"""
    if side=="B":
        code+=f"""
def skipped : Program := {{Pair.b with funcs := Pair.b.funcs.set 1 {{bOriginal.fn with body := .skip}}}}

theorem changedDestructor :
    skipped.funcs[1]?.map Func.name = some bOriginal.key ∧
    ¬Transport.Realization b.action skipped Pair.ab destroy := by
  refine ⟨rfl,?_⟩
  intro bad
  have mismatch := bad.source.exactRead.trans {selected}.exactRead.symm
  have body := congrArg (fun r => r.functions.head?.map Func.body) mismatch
  change some Stmt.skip = some bOriginal.fn.body at body
  cases body
"""
    targets=["changed","absence"]+(["changedDestructor"] if side=="B" else [])
    return code+"end ReadRole\n"+prints("ReadRole."+n for n in targets)


class RecordMap(Roles):
    ROW="record-map"
    SELF=BASE+"b1_record_map.py"
    POLICY="32ab2b50b99ccbac42061b7c47f5c978a93456cecc71e05ab16d621651b8a515"
    SITES=["api-a","api-b"]

    def endpoints(self,slot):
        side=slot["case"][-1].upper()
        return dict(projection="ReadRole.source"+side,transport="ReadRole.mapped"+side,
                    link="ReadRole.to"+("BA" if side=="A" else "AB"))

    def controls(self,slot):
        out={"selection:changed-lookup":["ReadRole.changed","ReadRole.absence"]}
        if slot["case"]=="api-b":
            out["selection:changed-destructor"]="ReadRole.changedDestructor"
        return out

    def archives(self,site):
        return [EDIT+"Shared.lean",EDIT+"SharedIdentityAudit.lean"]

    def sections(self,site,arm):
        return map_sections(site[-1].upper(),arm=="shared")

    def body(self,site,arm):
        side,shared=site[-1].upper(),arm=="shared"
        return {SOURCE:source(side,shared),MEASURE:"".join(self.sections(site,arm).values()),
                NEG:negative(side,shared)}

    def evidence(self,site,arm):
        side,shared=site[-1].upper(),arm=="shared"
        op="advance" if side=="A" else "destroy"
        checked=mapped(side,shared)
        banned=[checked[0]]+([] if shared else [D])
        needed=["ReadRole.source"+side,"Theseus.Framework.Binding.Holds.exactRead"]+([F+"binding"] if shared else [])
        checks=[checked,["ReadRole.changed",banned,needed],
                ["ReadRole.absence",banned,["Theseus.Framework.Binding.Holds.absent"]+([F+"absent"] if shared else [])]]
        if side=="B":
            checks.append(["ReadRole.changedDestructor",banned+["ReadRole.changed"],needed])
        return checks,[[checked[0],"LinkedShift."+op]],[[[m],[] if shared else [D],[]] for m in [SOURCE,MEASURE,NEG]]


assign=RecordMap()
project,sources,produce,check=assign.project,assign.sources,assign.produce,assign.check
