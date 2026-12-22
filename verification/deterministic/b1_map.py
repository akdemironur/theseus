"""Explicit substitution and checked alignment through the same client declaration cut."""
from pathlib import Path

import b1_traces as t

DIR="tests/framework/assembly/"
SHIFT="tests/framework/Shift.lean"
EDGE="tests/framework/Transport.lean"
BLOCK=DIR+"Blocks.lean"
BAD=DIR+"BlocksControls.lean"
PINS={
    "tests/framework/Shift.lean": "d3c3f32cda6eeb0fbecafec3d59dd0eebccf68afa6bc567b859ccdca5975d3d1",
    "tests/framework/Transport.lean": "0c9f6857fc4460b946b04884789f847c5208caba688e4405abccde4c61aba67f",
    "tests/framework/assembly/Blocks.lean": "5b228cb3b59b406116ad7d39ef89b25854d3dee9ee58cf6ad6617864481a813e",
    "tests/framework/assembly/BlocksControls.lean": "7537c9a14f1a8c0c5c01f29f0adb57cfa8869b83231b95ba3f0af623e18ebdbc",
    "tests/framework/assembly/Origin.lean": "cf580e1275f7b0a6f67b1177181cdd62d60f605e700b09f6b3bc1e0ae377cea3",
    "tests/framework/assembly/ScopePair.lean": "1ae4f167ffbae22eb43f9b1b7c52e0a765e7acc34de401d7ab5d172f4ca5158d",
    "verification/deterministic/pair/generate.py": "9662245b77cf4ef7df01a8d2ed70854e3ef10e3da05d10a77bd0e5a6f85d15e5"
}
NATIVE=("A","B","AB","BA","ClientAB","ClientBA")
INPUT,LINK,PROBE,AUDIT="MappingInput","MappingLink","MappingReject","MappingAudit"
FW="Theseus.Framework."
NS="MapTrial."
BEGIN="""
namespace MapTrial
open Theseus Framework Assembly Transport Pair.ScopeTest
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

"""
END="\nend MapTrial\n"

# The full source-side table is supplied to the explicit proof, not obtained by alignment.
A_TABLE="""[("d0","d5"),("d1","d6"),("d2","d7"),("d3","d8"),
    ("d4","d9"),("d5","d10"),("d6","d11"),("d7","d12"),
    ("d8","d13"),("d9","d14"),("d10","d15"),("d11","d16"),
    ("d12","d17"),("d13","d18"),("d14","d19"),("d15","d20"),
    ("d16","d21"),("d17","d22"),("d18","d23"),("d19","d24"),
    ("d20","d25"),("d21","d26"),("d22","d27"),("d23","d28"),
    ("d24","d29"),("d25","d30"),("d26","d31"),("d27","d32"),
    ("d28","d33"),("d29","d34"),("d30","d35"),("d31","d36")]"""
B_TABLE='[("d0","d32"),("d1","d33"),("d2","d34"),("d3","d35"),("d4","d36")]'


def first(s):
    return s["case"]=="api-a"


def manual(s):
    return s["arm"]=="explicit-realization"


def shape(s):
    return ("b","a","ba","advance","1 6") if first(s) else ("a","b","ab","destroy","3 15")


def choice(s):
    if manual(s):
        return f"""def table : List (String × String) :=
  {A_TABLE if first(s) else B_TABLE}

def chosen : Names := fun x => (table.lookup x).getD x
"""
    return "def chosen : Names := align "+("Pair.a Pair.ba 1 5" if first(s) else "Pair.b Pair.ab 3 14")+"\n"


def provider(s):
    a,b,q,op,pos=shape(s)
    selection=t.read(SHIFT,*([(12,17),(25,25),(27,28)] if first(s) else [(18,23),(26,26),(29,30)]))
    join=t.read(BLOCK,(23,25) if first(s) else (19,21))
    join=t.once(join,"theorem "+q,"theorem joined").replace("in"+q.upper(),"chosen")
    if manual(s):
        proof=t.read(SHIFT,(33,34) if first(s) else (37,38))
    else:
        proof=t.read(BLOCK,(48,49) if first(s) else (52,53))
        proof=t.once(proof,"checked."+("right" if first(s) else "left"),"joined").replace("ShiftTest.","")
    return (t.imported([FW+"Assembly",FW+"SelectionMode","ScopePair","Origin"])+BEGIN+
            selection+"\n"+choice(s)+"\n"+join+f"""
theorem moved : {b}.Checked Pair.{b} Pair.{q} {op} 0 1 {pos} :=
"""+proof+f"""
theorem injective : Function.Injective (relocate (a:=Pair.{a}) (b:=Pair.{b}) id chosen) :=
  joined.injective

theorem total (x : String) :
    x ∈ ids Pair.{q} ↔ ∃ u : Assembly.Local Pair.{a} ⊕ Assembly.Local Pair.{b}, relocate id chosen u = x :=
  coverage (l:=id) (r:=chosen) (a:=Pair.{a}) (b:=Pair.{b}) (q:=Pair.{q}) (by decide +kernel) x

theorem absent (k : String) (l : k ∉ Pair.{a}.funcs.map Func.name) (r : k ∉ Pair.{b}.funcs.map Func.name) :
    (Binding.read Pair.{q} k).functions = [] ∧ (Binding.read Pair.{q} k).constant = false :=
  joined.absent l r
"""+END)


def link(s):
    a,b,q,op,pos=shape(s)
    client="Pair.client"+q.upper()
    return t.imported([INPUT])+BEGIN+f"""theorem installed : Header.Linked Pair.{q} {client} := by
  constructor <;> first | rfl | decide

theorem mapped : {b}.Checked Pair.{b} {client} {op} 0 1 {pos} :=
  moved.link installed

structure Delivery (ρ : Names) : Prop where
  origins : AssemblyOrigin.Evidence
  together : Joined id ρ Pair.{a} Pair.{b} Pair.{q}
  left : Assembly.Embeds id Pair.{a} Pair.{q} 0 0
  right : Assembly.Embeds ρ Pair.{b} Pair.{q} Pair.{a}.records.length Pair.{a}.funcs.length
  disjoint : Function.Injective (relocate (a:=Pair.{a}) (b:=Pair.{b}) id ρ)
  allIds : ∀ x, x ∈ ids Pair.{q} ↔ ∃ u : Assembly.Local Pair.{a} ⊕ Assembly.Local Pair.{b}, relocate id ρ u = x
  missing : ∀ k, k ∉ Pair.{a}.funcs.map Func.name → k ∉ Pair.{b}.funcs.map Func.name →
    (Binding.read Pair.{q} k).functions = [] ∧ (Binding.read Pair.{q} k).constant = false
  deleted : ∀ k ∈ AssemblyOrigin.deleted, Binding.read {client} k = ⟨k,[],false⟩ ∧
    {client}.funcs.find? (·.name == k) = none ∧
    {client}.funcs.any (fun f => f.name == k && f.nonThrowing) = false
  header : {b}.Checked Pair.{b} Pair.{q} {op} 0 1 {pos}
  link : Header.Linked Pair.{q} {client}
  client : {b}.Checked Pair.{b} {client} {op} 0 1 {pos}

theorem deliver : Delivery chosen :=
  ⟨AssemblyOrigin.origins,joined,joined.embeddings.1,joined.embeddings.2,injective,total,absent,
    fun _ mem => AssemblyOrigin.missingClient{q.upper()}.absent mem,moved,installed,mapped⟩

def Goal := ∃ ρ, Delivery ρ
theorem linked : ∃ ρ, Delivery ρ := ⟨chosen,deliver⟩
"""+END


def controls(s):
    a,b,q,op,pos=shape(s)
    if first(s):
        challenge=t.read(BAD,(25,55)).replace("d26","d31").replace("d27","d32")
        challenge=challenge.replace("Pair.ab","Pair.ba").replace("13","18")
        challenge=t.once(challenge,"inAB Pair.a Pair.b","chosen Pair.b Pair.a")
        challenge=t.once(challenge,"ab.methods.symm","joined.methods.symm")
    else:
        challenge=t.once(t.read(BAD,(11,23)),"destroy.sourceDecl","moved.sourceDecl")
    collision=t.read(BAD,(57,62)).replace("Pair.a Pair.b",f"Pair.{a} Pair.{b}")
    missing=t.read(EDGE,(12,12),(14,22),(42,42),(86,102))
    return (t.imported([LINK])+BEGIN+f"""def captured : Program :=
  {{Pair.{b} with funcs := Pair.{b}.funcs.modify 1 fun f =>
    {{f with body := .seq [f.body, .decl ⟨"this",.int,false⟩ (.lit ⟨.int,.prvalue,""⟩ 0)]}}}}

theorem noCapture : eligible Pair.{b} = true ∧ eligible captured = false :=
  ⟨check{b.upper()}, by decide +kernel⟩

theorem stale : ¬ Realization ({{{b} with new := {b}.old}} : Shift).action Pair.{b} Pair.{q} {op} := by
  intro bad
  have mismatch := congrArg (fun r => (r.head?.bind fun x => x.fields.head?).map Param.id)
    bad.shifted
  exact (by decide : {b}.old ≠ {b}.new) (Option.some.inj mismatch.symm)

"""+collision+"\n"+challenge+"\nnamespace Dispatch\nopen Theseus.Logic\n"+
            missing+"\nend Dispatch\n"+END)


def audit(s,target,roots,mods):
    blocks=", `Theseus.Framework.Assembly.align, `Theseus.Framework.Assembly.Embeds.method" if manual(s) else ", `MapTrial.table"
    need=["Binding.fresh","table"] if manual(s) else ["Binding.fresh","Assembly.Embeds.method","align","joined"]
    return (t.imported([PROBE,"tests.framework.AuditParts"])+BEGIN+"open Lean Tests\n\n"+
            t.assumptions(roots)+t.compare_type(target,"Goal")+f"""set_option maxHeartbeats 30000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let deny := [`Lean.trustCompiler, `Lean.ofReduceBool, `Lean.ofReduceNat,
     `Combined, `ShiftTest, `Blocks, `LinkedShift, `Transported, `Theseus.run{blocks}]
  checkPass env [``linked] deny [``deliver, ``joined, ``chosen, ``AssemblyOrigin.origins,
    ``Joined.embeddings, ``injective, ``Joined.injective, ``total, ``coverage,
    ``absent, ``Joined.absent, ``AssemblyOrigin.Missing.absent,
    ``moved, ``mapped, ``installed, ``Transport.Shift.Checked.link, ``Pair.client{shape(s)[2].upper()}]
  checkPass env [``moved] deny {t.quoted(need[:1] if manual(s) else need)}
  checkPass env [``chosen] deny {t.quoted(need[1:2] if manual(s) else ["align"])}
  checkParts env [`MappingInput, `MappingLink] deny [``linked]
  checkPass env {t.quoted(roots)} deny []
"""+t.report(mods,s)+END)


def support_graph():
    for name,h in PINS.items():
        t.same(t.p.digest(t.ROOT/name),h,"map template "+name)
    native={}
    for m in NATIVE:
        unit=t.p.n.phases.generate.UNITS[m]
        native[m]=dict(definition=unit.name,files=unit.sources(),flags=unit.command(Path(m+".lean"))[6:])
    graph={}
    def visit(m):
        if m in graph or m.partition(".")[0] in t.p.catalog.EXTERNAL:
            return
        if m in native:
            base,path,deps="@translations",m+".lean",["Theseus.Declarations"]
        else:
            if m in ("ScopePair","Origin"):
                base,path=DIR[:-1],DIR+m+".lean"
            else:
                t.need(m.startswith(("Theseus.","tests.framework.")),"flat dependency "+m)
                base,path=t.p.catalog.source(m)
            deps=t.p.catalog.imports(m,path)
        active=not m.startswith("Theseus.") or m in (FW+"Assembly",FW+"AssemblyScope")
        graph[m]=dict(base=base,path=path,imports=deps,compile=active)
        for u in deps:
            visit(u)
    for m in [FW+"Assembly",FW+"SelectionMode","ScopePair","Origin","tests.framework.AuditParts"]:
        visit(m)
    return graph,native


class Map(t.Review):
    ROW="map"
    POLICY="8e57a1471299f1f8c3e351c05fa3868fdf34121f7524d5be3e061b5cdc8b031e"
    SELF=t.p.BASE+"b1_map.py"
    SITES,ARMS=["api-a","api-b"],["explicit-realization","checked-map"]
    CHARGES=["embedding","closure","absences","disjointness"]
    MEASURED,AUDIT,PINS=LINK,AUDIT,PINS

    def target(self,s):
        return NS+"linked"

    def endpoints(self,s):
        return {"embedding":[NS+m for m in ("joined","injective","total","absent")],
                "realization":[NS+"moved"],"link":[NS+m for m in ("installed","mapped","deliver","linked")]}

    def controls(self,s):
        changed="owner-swap" if first(s) else "changed-cleanup"
        return {"selection:capture":[NS+"noCapture"],"selection:cross-package-collision":[NS+"overlap"],
                "selection:stale-layout":[NS+"stale"],
                "selection:"+changed:[NS+("wrongArgument" if first(s) else "missingDelete")],
                "proof:missing-choice":[NS+"Dispatch.fixedAgrees",NS+"Dispatch.rejectDroppedChoice"]}

    def roots(self,s):
        return [n for roles in (self.endpoints(s),self.controls(s)) for group in roles.values() for n in group]

    def lean(self,s):
        texts={INPUT:provider(s),LINK:link(s),PROBE:controls(s)}
        texts[AUDIT]=audit(s,self.target(s),self.roots(s),list(texts))
        return texts

    def support(self):
        return support_graph()

    def design(self,folder,s,deps):
        texts=self.lean(s)
        case=t.p.graph(folder,texts,deps,AUDIT)
        active=t.p.links.restrict(LINK,case["graph"],case["native"])
        t.same(active["order"],case["order"][:len(active["order"])],"positive first")
        t.same(sorted(case["native"]),sorted(NATIVE),"native pair")
        t.same(active["native"],case["native"],"all declarations in scope")
        t.need({FW+"Assembly",FW+"AssemblyScope","Origin","ScopePair"}.issubset(active["order"]),
               "uncompiled map or provenance")
        t.need({PROBE,AUDIT,"Shift","Blocks","BlocksInstall","CombinedResults","LinkedShift"}.isdisjoint(active["graph"]),
               "earlier solution in scope")
        return texts,case

    def charges(self,s):
        return {"embedding":[INPUT,FW+"Assembly"],"closure":[LINK,FW+"AssemblyScope","ScopePair"],
                "absences":[INPUT,LINK,"Origin"],"disjointness":[INPUT,"Origin",FW+"Assembly"]}

    def evidence(self,s,texts):
        proof=texts[INPUT]
        for flag in ("def table","table.lookup"):
            t.same(flag in proof,manual(s),"hand map scope")
        for flag in ("align Pair.","joined.embeddings.2.method"):
            t.same(flag in proof,not manual(s),"inferred map scope")
        t.need("moved.link installed" in texts[LINK] and "Delivery chosen" in texts[LINK],"client link")
        return dict(declarations=37,listed=(32 if first(s) else 5) if manual(s) else 0,
                    target="Pair.client"+shape(s)[2].upper(),shift=shape(s)[-1],sourcePosition="0 1",
                    header=shape(s)[2],operation=shape(s)[3],native=list(NATIVE),
                    constants=False,dispatchControl="generic",semanticTransport=False)


runner=Map()
project,sources=runner.project,runner.sources
bind,approved=runner.bind,runner.approved
produce,check=runner.produce,runner.check
