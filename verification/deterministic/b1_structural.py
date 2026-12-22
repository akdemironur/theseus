"""Matched structural route through two original open assignment judgments."""
import b1_extract as x
from b1_extract import m,p,NEG,NS,TEST,TAKE,FW,INPUT,same


REPLAY = TEST+"plan/ExtractionReplay.lean"
PROBE = TEST+"plan/ExtractionControls.lean"
SEP = FW+"Separation."
PINS = dict(x.PINS)
PINS.update({
    REPLAY:"17d25e2ba3f4cec098cfec4f9de62a35024fcf9bb567067f4a6d873aea9e6e3f",
    PROBE:"19ba9614feb96562af226c6e66d5751c4982ef263ccbf3de50002d2d9a2fd941",
    m.FF+"Separation.lean":"24cf348efc6be7b7e52018060da55bba1c850eef8c50343f8a6378759bd8418e",
    m.FF+"SeparationPlan.lean":"0964094f6bf830cd66a3f177a15dc4676187144e5ba8fbc3fea04ddb63ba94a7",
})
PROOF = [SEP+n for n in ("atTarget","replay","sound","partition","picked","selected",
                        "permute","flatten","Link.exactly")]


def certificate():
    src = x.read(REPLAY,PINS)
    # Bind all three occurrence IDs to the selected route, never to a
    # declaration from the reference implementation.
    ids = m.clip(src,"def left :", "def takeBoth")
    same(ids.count("``Routes.third"),3,"three source leaves")
    ids = ids.replace("``Routes.third","`"+NS+"route")
    defs = "open Framework.Separation\n"+ids+m.clip(src,"def freeze ","def double")
    links = m.clip(src,"def columns ","theorem bothLinks")
    return dict(reification=defs,links="section\n"+links+"end\n\n",
                certificate=x.ROUTE+"  cpp_take_checked single against takeOne using (oneLinks A F B)\n\n")


def control(checker):
    src = x.read(PROBE,PINS)
    header = "import "+INPUT+"\n"
    # Keep the certificate and replay engine out of the direct application.
    if not checker:
        defs = certificate()
        header += ("import Theseus.Framework.SeparationPlan\n\nnoncomputable section\nnamespace "+
                   NS[:-1]+"\n"+x.CTX+defs["reification"]+defs["links"]+"end "+NS[:-1]+"\n")
    else:
        header += "\nnoncomputable section\n"
    block = header+"namespace "+NEG[:-1]+"\n"+x.CTX.replace("Logic.Indexed Library ","")
    block += "open Framework.Separation "+NS[:-1]+"\n\n"
    block += """theorem denoted (A F B : Assertion) :
    Take (denote (columns A F B) takeOne.source)
      (denote (columns A F B) takeOne.requests) (denote (columns A F B) takeOne.frame) := by
  have h := oneLinks A F B
  rw [h.source.exactly,h.request.exactly,h.frame.exactly]
  exact route A F B

open Logic.Indexed in
theorem forged (γ : GName) (a : Addr) (g : Nat) (x : Int) :
    Take (integer γ a g x) (integer γ a g x) iprop(emp) := by
  fail_if_success
    have : Take (integer γ a g x) (integer γ a g x) (integer γ a g x) := Take.keep _
  exact Take.self _

"""
    block += m.clip(src,"def duplicate :","def reused :")
    for name in ["badIndex","trailingStep","duplicateId","lostFrame"]:
        stmt, = (line for line in src.splitlines() if line.startswith("theorem "+name+" "))
        block += stmt+"\n"
    block += "\n"+m.theorem(src,"generation")+"\n"
    return block+m.prints(["denoted","forged","badIndex","trailingStep",
                           "duplicateId","lostFrame","generation"])+"end "+NEG[:-1]+"\n"


def audit():
    # Test a corrupted assumption inventory in memory. Never synthesize a
    # declaration using native evaluation for the purpose of a control.
    return f"""  checkPass env [``{NEG}denoted] []
    [``{NS}route,``{NS}oneLinks,``Separation.Link.exactly]
  checkPass env [``{NEG}generation] [] [``Separation.atTarget,``Separation.sound]
  checkPass env [``{NEG}forged] [``Take.keep,``Take.repeatable] [``Take.self]
  unless {NS}left.root == ``{NS}route && {NS}middle.root == ``{NS}route &&
      {NS}right.root == ``{NS}route do throwError "wrong deletion owner"
  let allowed := fun (xs : Array Name) =>
    xs.all fun n => [``propext,``Classical.choice,``Quot.sound].contains n
  let names ← collectAxioms ``{NS}indexed
  unless allowed names && !(allowed (names.push `SplitInput._native.decide.ax)) do
    throwError "unexpected trust decision"
  logInfo "rejected extra native assumption"
"""


class Structural(x.Split):
    ROW,SELF = "structural",p.BASE+"b1_structural.py"
    POLICY = "977ed950a9e0ac3802637ceb337868d52f6efd7aee9e657c266ff17fa8c7d02a"
    ARMS = ["combinators","checker"]
    refs,pins = {REPLAY,PROBE,m.FF+"Separation.lean",m.FF+"SeparationPlan.lean"},PINS

    def endpoints(self,slot):
        denotation = [NEG+"denoted",SEP+"Link.exactly"]
        if slot["arm"]=="checker":
            denotation += [SEP+"sound",SEP+"partition"]
        return dict(denotation=denotation,take=[NS+"route",NS+"extract"],
                    indexed=[NS+"indexed",TAKE+"rule"],operation=[NS+x.op(slot["case"])])

    def controls(self,slot):
        return {"replay:duplicate-id":[NEG+"duplicateId"],
                "replay:wrong-index":[NEG+"badIndex",NEG+"trailingStep",NEG+"generation"],
                "proof:dropped-leftover":[NEG+"lostFrame"],"proof:forged-persistence":[NEG+"forged"],
                "audit:native-axiom":[NEG+"denoted",NS+"indexed"]}

    def pieces(self,slot):
        checker = slot["arm"]=="checker"
        setup = certificate() if checker else None
        required = [NS+"route"]+(PROOF+[NS+"oneLinks",NS+"single"] if checker else
                                 [TAKE+"right",TAKE+"last",TAKE+"self"])
        return x.application(slot["case"],setup),control(checker),required,audit()

    def marks(self,slot):
        return ["rejected extra native assumption"]

    def observations(self,slot,rows,controls):
        same([rows,controls],[[],[]],"unexpected planning")
        return dict(route=NS+"route",steps=[2] if slot["arm"]=="checker" else None)


assign = Structural()
project,sources,produce,check = assign.project,assign.sources,assign.produce,assign.check
