"""Specialized and common read projections applied inside real changed parents."""
import ast

import b1_records as r
from b1_records import (BASE, ROOT, cov, b, l, need, same, D, F, R, EDIT, PRE, SOURCE, MEASURE,
                        PEER, NEG, PINS, chunk, unique, edit, prints, source, map_sections, mapped)

EDITS=BASE+"pair/edits.py"
NAMES={"edit-a":("ReuseCount","Count.Replay","A"),"edit-b":("ReuseReset","OwnerReset.Replay","B")}


def overlay():
    """Apply exactly the public replacement in the two disjoint include closures."""
    original=l.read(PINS,EDITS)
    node,=[x for x in ast.parse(original).body if isinstance(x,ast.Assign)
           and [t.id for t in x.targets if isinstance(t,ast.Name)]==["EDITS"]]
    edits=ast.literal_eval(node.value)
    same(list(edits),["A","B"],"public edit keys")
    data={"lean-toolchain":l.read(PINS,"lean-toolchain").encode(),
          "lakefile.toml":b'name = "editedInputs"\n',
          "lake-manifest.json":(b'{"version":"1.2.0","name":"editedInputs","packagesDir":".lake/packages",'
                                b'"packages":[],"lakeDir":".lake"}\n')}
    provenance={}
    for stem,(rel,old,new) in edits.items():
        unit=b.n.phases.generate.UNITS[stem]
        f="examples/deterministic/"+rel
        need(f in unit.sources() and old!=new,"missing edit")
        for path in unit.sources():
            need(path not in data,"ambiguous public input")
            data[path]=l.read(PINS,path).encode()
        same(data[f].count(old),1,"one update site")
        data[f]=data[f].replace(old,new)
        provenance["Edit"+stem]={p:cov.digest(data[p]) for p in unit.sources()}
    return data,provenance


def preamble(site,shared):
    module,ns,side=NAMES[site]
    text=edit(module)
    pre=text[:text.index("theorem parent (")]
    # The direct destructor projector is charged only in the specialized proof.
    if shared and side=="B":
        pre=pre[:pre.index("/-- Project the same actual read")]
    domain=("ready : Ready a" if side=="A" else "support : inputs a")
    target=("Iteration a Pair.a body ∧ Iteration a Pair.editA edited" if side=="A" else
            "Parent a Pair.b 2 ∧ Parent a Pair.editB 3")
    return pre+f"""def Expected : Prop :=
  ∀ (a : Args), {domain.split(' : ')[1]} →
    {target} ∧
    plan.resolve (world a Pair.edit{side}) = (prior a).answer
end {ns}
"""


def revalidation(site,shared):
    module,ns,side=NAMES[site]
    raw=edit(module)
    intro=chunk(raw,"namespace "+ns+"\n","structure Args" if side=="A" else "def ctor")
    head="import RoleInputs\n"
    if shared:
        head+="import "+D+"\n"
        if side=="B":
            head+="import RoleSource\n"
    head+="noncomputable section\n"+intro
    if shared:
        text=chunk(edit("Shared"),"namespace "+side+"\n","end "+side+"\n")
        reads=chunk(text,"theorem reads ","\n\n")
        reads=unique(reads,"theorem reads ","theorem roleReads ")+"\n\n"
        if side=="B":
            reads=unique(reads,"sourceB.refresh","ReadRole.sourceB.refresh")
        head+="open Theseus.Framework.Dependencies\n\n"
    else:
        reads=f"""theorem roleReads (args : Args) : Plan.Matches (world args Pair.edit{side}) (prior args) :=
  ⟨fixed _ _,rfl,rfl,rfl⟩

"""
    parent=chunk(raw,"theorem parent (","#print axioms parent")
    parent=unique(parent,"theorem parent (","theorem currentParent (")
    old=chunk(parent,"  have current : Plan.Matches","  have before :")
    chosen="(roleReads a).matches" if shared else "roleReads a"
    parent=unique(parent,old,"  have current := "+chosen+"\n")
    if side=="B" and shared:
        parent=unique(parent,"(destructor current)",
                      "(ReadRole.sourceB.refresh (q := Pair.editB) (congrArg Prod.fst current.reads))")
    split=parent.index("  have current :=")
    return dict(imports=head,policyReads=reads,existingLocalLaw=parent[:split],premiseReadsAndParent=parent[split:],
        reports="end "+ns+"\n"+prints([ns+".roleReads",ns+".currentParent"]))


def negative(site,shared):
    _,ns,side=NAMES[site]
    cfg,proj,expected=("policy",".2.2.2",3) if side=="A" else ("cfg",".2.2.2.2.2",2)
    text=f"""import RoleMeasured
import Rejection
namespace {ns}
open Theseus Theseus.Framework Theseus.Framework.Revalidate

theorem noFuel (a : Args) :
    let changed := {{world a Pair.edit{side} with policy := {{{cfg} with fuel := 0}}}}
    ¬ Plan.Matches changed (prior a) ∧ plan.resolve changed ≠ (prior a).answer := by
  intro changed
  constructor
  · intro stale
    have bad : 0 = {expected} := congrArg (fun v : plan.Inputs => v{proj}.fuel) stale.reads
    cases bad
  · intro same
    have bad : false = true := congrArg (fun v : plan.Answer => v{proj}.isSome) same
    cases bad

end {ns}
"""+prints([ns+".noFuel"])
    if shared:
        absence=chunk(edit("SharedIdentity"),"namespace Absence\n","#print axioms initial")
        text+="""
namespace ReadRole
open Theseus Theseus.Framework Theseus.Framework.Dependencies Theseus.Framework.Revalidate
"""+absence+"end Absence\nend ReadRole\n"+prints(["ReadRole.Absence.negativeLookup"])
    return text


class RecordReuse(r.Roles):
    SELF=BASE+"b1_record_reuse.py"
    ROW="record-reuse"
    POLICY="7f6eeef4c24ff5d24db5d38fbf6bb2b4a33131415cdd3f58bc9d31f1d78ca767"
    SITES=list(NAMES)
    EXTRA=("edited",)
    COHORT="maintenance"

    def support(self):
        flat,native=super().support()
        for stem in ("A","B"):
            need("Edit"+stem not in flat and "Edit"+stem not in native,"native collision")
            native["Edit"+stem]=dict(native[stem],definition="Pair.edit"+stem)
        return flat,native

    def material(self,folder,ctx,create):
        data,origins=overlay()
        directory=folder/"edited"
        if create:
            directory.mkdir(mode=0o700)
            for path,content in data.items():
                p=directory/path
                p.parent.mkdir(parents=True,exist_ok=True)
                with p.open("xb") as fp:
                    fp.write(content)
        b.replay.exact_dir(directory,list(data))
        for path,content in data.items():
            f=directory/path
            need(f.stat().st_nlink==1 and f.read_bytes()==content,"changed copy "+path)
        for name,hashes in origins.items():
            same(list(hashes),ctx["case"]["native"][name]["files"],"edited include closure")
        return origins

    def steps(self, folder, ctx):
        for step in super().steps(folder,ctx):
            if step["name"] in ("write-EditA","read-EditA","write-EditB","read-EditB"):
                step=dict(step,cwd=str(folder/"edited"))
            yield step

    def endpoints(self,slot):
        _,ns,side=NAMES[slot["case"]]
        return dict(projection=ns+".roleReads",revalidate=R+"Plan.Checked.use",parent=ns+".currentParent")

    def controls(self,slot):
        _,ns,_=NAMES[slot["case"]]
        return {"revalidation:policy-drift":ns+".noFuel","revalidation:lost-absence":
                ("ReadRole.Absence" if slot["arm"]=="shared" else "Pair.Rejection")+".negativeLookup"}

    def archives(self,site):
        return [EDIT+m+".lean" for m in (NAMES[site][0],"Shared","SharedIdentity","SharedIdentityAudit")]+[
                "lean-toolchain",EDITS]

    def sections(self,site,arm):
        return revalidation(site,arm=="shared")

    def body(self,site,arm):
        shared=arm=="shared"
        texts={PRE:preamble(site,shared)}
        both=site=="edit-b"
        if both and shared:
            texts[SOURCE]=source("B",shared)
        texts[MEASURE]="".join(self.sections(site,arm).values())
        if both:
            if not shared:
                texts[SOURCE]=source("B",shared)
            texts[PEER]="".join(map_sections("B",shared).values())
        texts[NEG]=negative(site,shared)
        return texts

    def evidence(self,site,arm):
        _,ns,side=NAMES[site]
        shared=arm=="shared"
        visible=["Pair.edit"+side,"Pair."+side.lower(),R+"Plan.coverage",R+"Plan.Checked.revalidate",
                 R+"Plan.Checked.use",ns+".roleReads",R+"Policy.choose",R+"Plan.capture",R+"Plan.resolve"]
        banned=[ns+".parent","Shared","Direct","Pair.Rejection","Pair.edit"+("B" if side=="A" else "A"),
                "ReadRole.mappedB","ReadRole.toAB","LinkedShift"]
        if shared:
            visible.extend([F+"matches",D+".Reads.capture"])
        else:
            banned.append(D)
        if side=="B":
            visible.extend(["OwnerReset."+n for n in [
                "Nested.enter","Nested.body","Nested.teardown","Replace.capture","Replace.dropSaved",
                "Replace.dropOld","Replace.liftReplacement"]]+["ShiftTest.mapB"])
            if shared:
                visible.extend(["ReadRole.sourceB",F+"refresh"])
                banned.append(ns+".destructor")
            else:
                visible.append(ns+".destructor")
        else:
            visible.extend(["Count."+n for n in ["Cursor.advance","Counter.increment","Counter.assign","Readable.compare"]])
        old="Pair.Rejection.negativeLookup"
        checks=[[ns+".currentParent",banned,visible],
                [ns+".noFuel",[ns+".currentParent"],[ns+".prior",ns+".world",R+"Plan.resolve"]]]
        types=[]
        if side=="B":
            checks.append(mapped("B",shared))
            types.append(["ReadRole.mappedB","LinkedShift.destroy"])
        if shared:
            other="ReadRole.Absence.negativeLookup"
            checks.append([other,[old,"Shared"],["ReadRole.Absence."+m for m in
                          ("absent","initial","focused","attach","reject")]+[F+"matches",D+".Reads.capture"]])
            types.append([other,old])
        else:
            checks.append([old,[D],["Pair.Rejection.beforeJoin",R+"Plan.Matches"]])
        return checks,types,[[[m],[] if shared else [D],[]] for m in self.body(site,arm)]

    def prices(self,case,slot,texts,raw):
        out=super().prices(case,slot,texts,raw)
        data,origins=overlay()
        amounts={f:b.n.lex(data[f].decode(),".hpp") for hashes in origins.values() for f,h in hashes.items()
                 if h!=PINS[f]}
        same(len(amounts),2,"two charged edits")
        out["byStage"]["changedInputs"]=amounts
        out["tokens"]["changedInputs"]=sum(amounts.values())
        out["allTokens"]+=sum(amounts.values())
        out["editedOrigins"]=origins
        return out


assign=RecordReuse()
project,sources,produce,check=assign.project,assign.sources,assign.produce,assign.check
