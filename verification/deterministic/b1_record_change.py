"""One changed destructor, two independent decisions and an identity audit."""
import b1_records as r
import b1_record_reuse as u
from b1_records import (b, cov, need, same, D, F, R, l, BASE, EDIT, PRE, SOURCE, MEASURE,
                        PEER, NEG, AUDIT, unique, chunk, edit, prints)

EXTRA_PINS = {
    EDIT+"Direct.lean":"9c5653709866d99accec042b03a84315d1a8f0a6d503e55007d5e2e93257a92f",
    EDIT+"SharedIdentityDirect.lean":"9676132a6ca7ca305785b13fba3f912afe02b7938d963d8363fcdecca88dfaef",
}
COPY_SOURCE = "RoleOther"
ONE = "ReadRole."
TWO = "OtherRole."
BIND = "Theseus.Framework.Binding.Holds."
MUTANT = "Pair.Rejection.leaky"


def premise(shared):
    # Only the inputs of the unchanged reset plan. The parent implementation,
    # edited theorem and its bundled negative result are absent.
    text = edit("ReuseReset")
    prefix = text[:text.index("def ctor")] + chunk(text, "structure Args", "def word")
    if not shared:
        prefix += chunk(text, "theorem destructor ", "theorem parent (")
    return prefix + "end OwnerReset.Replay\n"


def sections(shared):
    items = r.map_sections("B", shared)
    items["header"] = "import RoleInputs\n" + items["header"]
    items["transport"] = unique(items["transport"], "end ReadRole\n", "\n")
    header = "open OwnerReset OwnerReset.Replay OwnerDestroy\nopen Theseus.Framework.Revalidate\n"
    reports = [ONE+"toAB", ONE+"mappedB"]
    if shared:
        capture = chunk(edit("SharedIdentity"), "theorem reads ", "#print axioms sourceB")
        capture = "open "+D+"\n"+capture
        reports.append(ONE+"reads")
    else:
        code = l.read(EXTRA_PINS, EDIT+"Direct.lean")
        capture = chunk(code, "theorem dispatch ", "theorem teardown ")
        capture = unique(capture, "ShiftTest.mapB.source.destroyStep", "sourceB.destroyStep")
    items.pop("reports")
    return dict(items, currentRead=header+capture, reports="end ReadRole\n"+prints([*reports, ONE+"dispatch"]))


def rejects(shared):
    # Both readers observe the very same indexed update in imported Rejection.
    body = "import RoleInputs\nimport Rejection\n"
    if shared:
        code = edit("Shared")
        body += """import RoleSource
namespace ReadRole
open Theseus Theseus.Framework Theseus.Framework.Revalidate
open ShiftTest (b destroy bOriginal)
open OwnerReset OwnerReset.Replay OwnerDestroy

""" + chunk(code, "theorem rejectMap :", "theorem lostAbsence ")
        body += unique(chunk(code, "theorem rejectMatches ", "theorem rejectReplay "),
                       "theorem rejectMatches ", "theorem rejectReplay ")
    else:
        code = l.read(EXTRA_PINS, EDIT+"SharedIdentityDirect.lean")
        body += "namespace ReadRole\n" + chunk(code, "open Theseus ", "#print axioms rejectMap")
    return body + "end ReadRole\n" + prints([ONE+"rejectMap", ONE+"rejectReplay"])


def identity(shared):
    code = chunk(edit("SharedIdentityAudit"), "private def proof ", "private def mapSource ")
    if shared:
        code += chunk(edit("SharedIdentityAudit"), "private def mapSource ", "private def copies ")
    else:
        # In the direct proof the first of eight Realization fields and
        # the source of destroyStep each consume the same Holds declaration.
        code += """private def shared (map replay : Name) : CoreM Name := do
  let selection ← argument map ``Transported.destroy 6
  let a ← argument selection ``Theseus.Framework.Transport.Realization.mk 8
  let b ← argument replay ``Theseus.Framework.Binding.Holds.destroyStep 8
  unless a == b do throwError "separate facts {a} and {b}"
  return a

"""
    code += """private def crossed (left right : Name) (expected : String) : CoreM Unit := do
  try
    discard <| shared left right
  catch ex =>
    unless (← ex.toMessageData.toString) == expected do throw ex
    return
  throwError "separate declarations accepted"

"""
    names = ["sourceB", "toAB", "mappedB", *(["reads"] if shared else []), "dispatch"]
    pairs = ",".join(f"(``{ONE}{n},``{TWO}{n})" for n in names)
    checks = f"""  let pairs : List (Name × Name) := [{pairs}]
  for (left,right) in pairs do
    let x ← proof left
    let y ← proof right
    let copy := x.value.replace fun e => do
      let .const n ls := e | none
      return mkConst (← pairs.lookup n) ls
    unless x.type == y.type && copy == y.value do throwError "different proof copies"
  unless (← shared ``ReadRole.mappedB ``ReadRole.dispatch) == ``ReadRole.sourceB &&
      (← shared ``OtherRole.mappedB ``OtherRole.dispatch) == ``OtherRole.sourceB do
    throwError "wrong argument supplier"
  crossed ``ReadRole.mappedB ``OtherRole.dispatch "separate facts ReadRole.sourceB and OtherRole.sourceB"
  crossed ``OtherRole.mappedB ``ReadRole.dispatch "separate facts OtherRole.sourceB and ReadRole.sourceB"
"""
    if shared:
        checks += f"""  unless (← argument ``ReadRole.rejectMap ``{F}binding 1) == ``ReadRole.sourceB &&
      (← argument ``ReadRole.rejectReplay ``{F}refresh 2) == ``ReadRole.sourceB do
    throwError "different binding on mutation"
"""
    return code, checks+'  logInfo "rejected crossed binding arguments in both directions"\n'


class RecordChange(u.RecordReuse):
    ROW = "record-change"
    SELF = BASE+"b1_record_change.py"
    POLICY = "c4471c9e94d7e8c52b02e281f7028423fda4643cde2b994f6ceb6e33ee7444dd"
    SITES, COHORT = ["api-b"], "public"

    def base_slots(self, matrix):
        row, = [x for x in matrix["rows"] if x["id"] == self.ROW]
        same(b.key(row), self.POLICY, "record-change policy")
        slots = {}
        for s in cov.slots(dict(matrix,rows=[row]), []):
            same([s[k] for k in "trial protocol output lane input cohort condition".split()],
                 [1,"ordered","first","serial",self.INPUT_MODE,self.COHORT,None], "record-change protocol")
            same(s["controls"], list(self.controls(s)), "record-change controls")
            same(s["replay"], list(self.endpoints(s)), "record-change roles")
            slots["slot/"+s["slot"]] = s
        self.roster(list(slots.values()))
        return slots

    def proposals(self, root, src, slots, routes, matrix, system):
        rows = self.base_slots(matrix)
        actual = {k:s for k,s in slots.items() if s["row"] == self.ROW}
        same(list(actual.items()), list(rows.items()), "record-change series")
        jobs, last = {}, 0
        for k,s in rows.items():
            j = self.command(root,src,s,system)
            if routes is not None:
                route = routes[k]
                same([route[f] for f in ("command","output","ordinal")],
                     [b.key(j), j["output"], 0], "record-change job")
                need(last < b.intval(route["wave"],1), "record-change order")
                last = route["wave"]
            jobs[k] = j
        return jobs,{}

    def endpoints(self, slot):
        return dict(projection=ONE+"sourceB",transport=ONE+"mappedB",revalidate=ONE+"dispatch")

    def controls(self, slot):
        return {"selection:transport-changed-destructor": ONE+"rejectMap",
                "revalidation:reuse-changed-destructor": ONE+"rejectReplay",
                "audit:separate-fact-copies": AUDIT+"/rejected crossed binding arguments in both directions"}

    def archives(self, site):
        return [*super().archives("edit-b"), *EXTRA_PINS]

    def inputs(self, case, slot, texts):
        same(str(r.Path(u.__file__).resolve()),str(b.ROOT/u.RecordReuse.SELF),"overlay adapter origin")
        for p in EXTRA_PINS:
            l.read(EXTRA_PINS,p)
        return super().inputs(case,slot,texts) | {u.RecordReuse.SELF}

    def sections(self,site,arm):
        return sections(arm == "shared")

    def body(self, site, arm):
        shared = arm == "shared"
        read = r.source("B",shared)
        both = "".join(self.sections(site,arm).values())
        return {PRE: premise(shared), SOURCE:read, MEASURE:both,
                COPY_SOURCE:read.replace("ReadRole","OtherRole"),
                PEER:unique(both.replace("ReadRole","OtherRole"), "import RoleSource","import "+COPY_SOURCE),
                NEG:rejects(shared)}

    def evidence(self,site,arm):
        shared = arm == "shared"
        ban = ["Shared","Direct","OwnerReset.Replay.parent","OwnerReset.Replay.deletedBody","OtherRole"]
        if not shared:
            ban += [D]
        map_check = r.mapped("B",shared)
        map_check[1].extend(["OtherRole","Pair.Rejection",ONE+"dispatch"])
        method = "OwnerReset.Replay.destructor"
        reuse = [ONE+"sourceB","ShiftTest.mapB",R+"Plan.coverage",BIND+"destroyStep",
                 "Pair.editB","OwnerReset.Replay.prior"]
        if shared:
            reuse += [ONE+"reads",F+"matches",D+".Reads.capture",F+"refresh",F+"binding"]
        else:
            reuse += [method]
        changed = [MUTANT,"Pair.Rejection.noDelete"]
        tests = [map_check, [ONE+"dispatch",ban+["Pair.Rejection",ONE+"mappedB","Transported.destroy"],reuse],
            [ONE+"rejectMap",ban+[ONE+"rejectReplay",method],
             changed+["Theseus.Framework.Transport.Realization"]+([ONE+"sourceB",F+"binding"] if shared else [])],
            [ONE+"rejectReplay",ban+[ONE+"rejectMap","Transported.destroy"],
             changed+[BIND+"first"]+([ONE+"sourceB",F+"refresh"] if shared else [method])]]
        types = [[ONE+"mappedB","LinkedShift.destroy"]]+[
            [ONE+n,TWO+n] for n in ["sourceB","toAB","mappedB",*(["reads"] if shared else []),"dispatch"]]
        groups = [[[m], ([] if shared else [D]) + (["ReadRole"] if m in (COPY_SOURCE,PEER)
                   else ["OtherRole"]), []] for m in self.body(site,arm)]
        return tests,types,groups

    def projected(self,slot,texts,logs):
        same(list(logs),list(texts),"projection scope")
        site,arm = slot["case"],slot["arm"]
        checks,types,groups = self.evidence(site,arm)
        marks = ["rejected crossed binding arguments in both directions",*l.expectations(site,arm,checks,types)]
        decls = l.read_reports(texts,logs,AUDIT,marks)
        return dict(declarations=decls,typePairs=types,dependencies=checks,modules=groups,review=marks)

    def design(self, folder, slot, deps):
        site,arm = slot["case"],slot["arm"]
        texts = self.body(site,arm)
        body = l.audit(site,arm,list(texts),*self.evidence(site,arm))
        defs, checks = identity(arm=="shared")
        defs = ("open "+D+"\n" if arm=="shared" else "") + defs
        body = unique(body,"run_meta do",defs+"run_meta do")
        texts[AUDIT] = unique(body,"  let env ← getEnv\n","  let env ← getEnv\n"+checks)
        case = r.graph(folder,texts,deps)
        same(sorted(set(case["native"]) & {"EditA","EditB"}),["EditA","EditB"],"edited imports")
        for mod in (MEASURE,PEER):
            reachable = b.links.restrict(mod,case["graph"],case["native"])["graph"]
            same(D in reachable,arm=="shared","record ablation")
            need(set(reachable)&set(texts) == {PRE,mod,SOURCE if mod==MEASURE else COPY_SOURCE},"isolated routes")
            need("Rejection" not in reachable,"early mutation")
        return texts,case


assign = RecordChange()
project,sources,produce,check = assign.project,assign.sources,assign.produce,assign.check
