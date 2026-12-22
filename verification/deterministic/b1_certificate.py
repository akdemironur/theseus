"""The same queue and next-code operations with two independent arithmetic providers."""
import b1_traces as t

POLICY = "f9587fe67855fe05148a9efcd65fdb679bebe9876ff4d3a1529bb87019cc48b4"
PINS = {
    "tests/framework/pure/Certified.lean": "65a610db8daccd9600b2e131fa5b49de8192cd01801ebe9034ecf0e89aeb1888",
    "tests/framework/pure/Controls.lean": "252c0a03a02777b2756d52dc856112056eb65bd538bda9e094cc32e29f3cffdc",
    "tests/framework/pure/Proposals.lean": "0cc0de42febb096a3acb0c200a79e0c0338657aaeec42f4d61971ab67462aee5",
    "tests/framework/pure/Replay.lean": "fc7829e50238022b5fed332e551d5c15463124fbef849a32938bf8293e5df15e",
    "tests/framework/pure/Sites.lean": "91d1d2b482975ce0736bbb342cb0ffd0bc2ba0fef21060c251a6c0e8db434837",
    "Theseus/Framework/Integral.lean": "2d21feaaba40571feb885d6f93a9e6cc61f34dde7b13db9ba456d0483af631b5",
    "Theseus/Framework/IntegralRead.lean": "a6397ad95056f1c8ff7e5a6c0bf5225371dde494fddf75fb4c6b3520f5e53d17",
    "Theseus/Framework/Pure.lean": "e7099d7287253d9b4d433099a0114e996a522efa4aca6c49f898ceeea529a3a8",
    "Theseus/Framework/PureHints.lean": "60066552491cb65e4bf9e4ffb2c01b20357b3ce13c73f339e4b5e7c27bd4e962"
}

DIR = "tests/framework/pure/"
SITE = "tests.framework.pure.Sites"
FW = "Theseus.Framework."
PURE = FW+"Pure"
NS = "Theseus.Tests.PureSites.Meter"
INPUT,REJECT,PROPOSE,AUDIT = "CertInput CertReject CertProposal CertAudit".split()


def cut(module,*spans):
    return t.read(DIR+module+".lean",*spans)


def linear(s):
    return s["case"]=="queue"


def trace(s):
    return s["arm"]=="internal-trace"


def unit(imports,body):
    return t.imported(imports)+"namespace "+NS+"\n"+body+"\nend "+NS+"\n"


def data(s):
    return cut("Replay",(9,22) if linear(s) else (59,68))


def obligation(s):
    if linear(s):
        statement = t.once(cut("Replay",(30,31)),"queueBound","obligation")
        return (data(s)+cut("Replay",(23,29))+statement+cut("Replay",(32,36))
                if trace(s) else statement+"  omega\n")
    statement = t.once(cut("Replay",(69,71)),"next","obligation")
    return (data(s)+statement+cut("Replay",(72,82)) if trace(s) else statement+"""
  apply Width.prove
  · simp (config := {maxSteps := 64}) only [Width.Representable,Fits] at fits ⊢
    first | omega | (split <;> omega)
  · simp (config := {maxSteps := 64}) only [Width.image,Width.modulus,Width.result,Fits] at fits ⊢
    first | omega | (split <;> omega)
""")


def source(s):
    # The only difference inside the operation itself is the recipient of the obligation.
    return t.once(cut("Certified",(73,78) if linear(s) else (11,31)),
                  "Trace.queueBound" if linear(s) else "Trace.next","obligation")


def application(s):
    imports = [SITE] + ([] if linear(s) else [FW+"IntegralRead"])
    if trace(s):
        imports.append(PURE)
    opens = "open Logic Framework Library.Integral Library.Queue Library.Circular\n"
    if not linear(s):
        opens += "open Framework.Integral\n"
    return unit(imports,opens+("open Framework.Pure\n" if trace(s) else "")+
                obligation(s)+"\n"+source(s))


def refusals(s):
    if linear(s):
        tests = cut("Controls",(10,25),(28,34),(62,65))+"""
-- Even the exact algebraic result of scaling the last row is invalid for a negative weight.
theorem forgedSign :
    Linear.check queueFacts ⟨0,0,2,-2147483648⟩ (.mul (-2) (.cite 2)) = false := by decide

-- The checker can cite a supplied row, but a false conclusion cannot justify itself.
theorem circular :
    Linear.check [signedSum] signedSum (.cite 0) = true ∧
    ¬ Valid ⟨2147483647,1,0⟩ [signedSum] := by
  refine ⟨by decide,?_⟩
  intro valid
  have absurd := valid signedSum List.mem_cons_self
  exact (by unfold Affine.Holds; decide : ¬ Affine.Holds ⟨2147483647,1,0⟩ signedSum) absurd

theorem slackConsequence {v : Env} (ctx : Valid v queueFacts) :
    Affine.Holds v ⟨-1,0,0,2147483647⟩ :=
  Linear.replay (t := .add (.add (.cite 0) (.cite 2)) (.slack 1073741824)) ctx (by decide)

theorem traceBudget : signedProof.cost = 6 ∧ turnProof.cost = 8 := by decide
"""
    else:
        tests = cut("Controls",(38,43),(45,51),(58,59))+"""
-- A negative coefficient may not reverse a signed input bound.
theorem forgedSign :
    Linear.check [⟨-1,0,0,2147483647⟩] ⟨2,0,0,-4294967294⟩ (.mul (-2) (.cite 0)) = false ∧
    Linear.check [⟨-1,0,0,2147483647⟩] ⟨-2,0,0,4294967294⟩ (.mul 2 (.cite 0)) = true := by decide

-- Substituting the requested conclusion as a premise still requires semantic evidence.
theorem circular :
    Modular.check .w32 [(incrementLeft,plusOne)] (incrementLeft,plusOne) (.rewrite 0) = true ∧
    ¬ Equalities ⟨-2,0,0⟩ [(incrementLeft,plusOne)] := by
  refine ⟨by decide,?_⟩
  intro valid
  have bad := valid (incrementLeft,plusOne) List.mem_cons_self
  exact (by decide : ¬ (incrementLeft.eval ⟨-2,0,0⟩ = plusOne.eval ⟨-2,0,0⟩)) bad

theorem subtractionConsequence (v : Env) :
    Congruent .w32 v (.minus incrementLeft (.wrap .w32 .x), .minus plusOne .x) :=
  Modular.replay (Γ := []) (t := .sub regular (.reduce .w32 .x))
    (by simp [Equalities]) (by decide)

theorem traceBudget : regular.cost = 5 ∧ wrap.cost = 9 := by decide
"""
    return unit([INPUT,PURE],cut("Controls",(6,6))+("\n" if trace(s) else data(s))+tests)


def proposal(s):
    body = cut("Proposals",(7,10),(19,19)) if linear(s) else cut("Proposals",(7,8),(13,15),(20,22))
    return unit([REJECT,FW+"PureHints"],body)


def operation(s):
    return NS+(".queueSpec" if linear(s) else ".referenceSpec")


def endpoints(s):
    denote = ("Theseus.Tests.PureSites.indexVC" if linear(s) else FW+"Integral.Width.prove")
    return {"denotation":[denote],"pure":[NS+".obligation"],"operation":[operation(s)]}


def controls(s):
    raw = {
        "replay:malformed":"absentRow oversizedSum" if linear(s) else "changedWidth disconnectedChain",
        "replay:omitted":"missingLinear missingBranch" if linear(s) else "missingChain absentHypothesis",
        "replay:irrelevant":"changedGoal zeroMultiplier redundantScale redundantSlack" if linear(s)
                            else "redundantChain changedHypothesis",
        "proof:negative-multiplier":"negativeMultiplier forgedSign" if linear(s) else "forgedSign",
        "proof:circular-premise":"circular emptyContext" if linear(s) else "circular falseMaxFact",
        "proof:forged-step":("wrongContradiction invalidAlternative strongerBound boundCounterexample "
                             "missingWrap doubleTurn zeroCapacity zeroDivisor" if linear(s)
                             else "incongruentLiterals narrowingAddition")}
    return {**{k:[NS+"."+n for n in v.split()] for k,v in raw.items()},
            "audit:native-evaluation":[AUDIT+".checkModules",AUDIT+".hiddenInstance"]}


def proposals(s):
    if not trace(s):
        return []
    names = "findSum findTurn unknownStronger" if linear(s) else "findIncrement findWrap unknownWidth unknownPremise"
    return [NS+"."+n for n in names.split()]


def roots(s):
    role = [x for group in endpoints(s).values() for x in group]
    deny = [x for k,g in controls(s).items() if not k.startswith("audit:") for x in g]
    extra = [NS+(".slackConsequence" if linear(s) else ".subtractionConsequence"),
             NS+".traceBudget",PURE+(".Linear.replay" if linear(s) else ".Modular.replay")]
    if trace(s) and linear(s):
        extra += [NS+".queueDenote"]
    return role+deny+extra+proposals(s)

def audit(s,mods):
    if linear(s):
        boundary = """abbrev Expected : Prop := ∀ {p : Program} {s : Site} {m : Memory} {q : Buffer Int}
    {n : Nat} {xs : List Int}, Header.Linked library p → Inside m s q →
    Represents q n xs → n ≤ 1073741824 → QueueVC p m q
abbrev Requested : Prop := Bound
"""
        required = ["queue","indexVC","tail","nextHead","Library.Queue.Source.push_def","Library.Queue.Source.pop_def"]
        replay = ["signedProof","turnProof","queueDenote","Framework.Pure.Linear.replay"]
    else:
        boundary = """abbrev Expected : Prop := ∀ {x : Int}, Fits x →
  RefSpec incrementProgram "next_code" x
    (if x = 2147483647 then -2147483648 else x+1)
    (if x = 2147483647 then -2147483648 else x+1)
abbrev Requested : Prop := ∀ {x : Int}, Fits x →
  Framework.Integral.Width.i32.image (Framework.Integral.Width.u32.result (Framework.Integral.Width.u32.image x + 1)) =
    (if x = 2147483647 then -2147483648 else x+1)
"""
        required = ["advance","referenceLink","Library.Integral.incrementProgram","Framework.Integral.Reader.binary",
                    "Framework.Integral.Width.prove","Framework.Write.spec"]
        replay = ["regular","wrap","Framework.Pure.Modular.replay"]
    deny = "[]" if trace(s) else "[`Theseus.Framework.Pure]"
    active = t.quoted(["obligation",*required,*(replay if trace(s) else [])])
    hint = ""
    if trace(s):
        method="linear" if linear(s) else "modular"
        hint=f"""  checkModules env [`{PROPOSE}] banned
    (``Framework.Pure.Hints.{method} :: {t.quoted(proposals(s))})
"""
    return unit([mods[-1],"tests.framework.AuditModules"],"""open Lean Logic Framework Library.Integral Library.Queue Library.Circular
"""+boundary+t.assumptions(roots(s))+t.compare_type(operation(s),NS+".Expected")+"""
run_meta do
  unless ← Meta.isDefEq (← getConstInfo ``obligation).type (mkConst ``Requested) do
    throwError "changed arithmetic obligation"

namespace Control
class Provider where
  proof : Requested
opaque forwarded : Requested := @obligation
local instance replacement : Provider := ⟨forwarded⟩
theorem inferred [Provider] : Requested := Provider.proof
theorem replaced : Requested := inferred
end Control

"""+f"""set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let banned := [`Lean.trustCompiler,`Lean.ofReduceNat,`Lean.ofReduceBool,`Theseus.Applications,
    `Theseus.Framework.Dispatch,`Theseus.Tests.PureSites.Native,`Theseus.Tests.PureSites.Certified,
    `Theseus.Tests.PureSites.Trace,`Theseus.Library.Queue.Inside.tail,
    `Theseus.Library.Queue.Inside.nextHead,`Theseus.Library.Circular.Represents.push_arithmetic,
    `Theseus.Library.Circular.Represents.pop_arithmetic]
  let never := `Theseus.Framework.Pure.Hints :: banned
  checkPass env [``{operation(s)}] (never ++ {deny}) {active}
  checkModules env [`{INPUT}] (never ++ {deny}) [``{operation(s)}]
  checkModules env [`{REJECT}] never [``traceBudget,``circular,``forgedSign]
  checkPass env {t.quoted(roots(s))} banned []
"""+hint+"""
  for forbidden in [``obligation,``Control.replacement] do
    let failed ← try
      checkPass env [``Control.replaced] [forbidden] []
      pure false
    catch ex =>
      let msg ← ex.toMessageData.toString
      unless msg.contains s!"depends on forbidden {forbidden}" do throw ex
      pure true
    unless failed do throwError "missed hidden provider dependency"
"""+t.report(mods,s))


def texts(s):
    result={INPUT:application(s),REJECT:refusals(s)}
    if trace(s):
        result[PROPOSE]=proposal(s)
    result[AUDIT]=audit(s,list(result))
    return result


class Certificate(t.Review):
    ROW,POLICY = "certificate",POLICY
    SELF = t.p.BASE+"b1_certificate.py"
    SITES,ARMS = ["queue","next-code"],["native-tactics","internal-trace"]
    MEASURED,AUDIT,JOB,PINS = INPUT,AUDIT,"pure",PINS
    CHARGES = ["reification","coercions","range-cases","trace-rules"]
    target,endpoints,controls = staticmethod(operation),staticmethod(endpoints),staticmethod(controls)
    roots,lean = staticmethod(roots),staticmethod(texts)

    def scope(self,s,case,active):
        positive = set(active["graph"])
        t.need(positive.isdisjoint({REJECT,PROPOSE,AUDIT,PURE+"Hints",FW+"DispatchMode"}),
               "controls, dispatcher or proposal visible")
        t.same(PURE in positive,trace(s),"trace visibility")
        t.same(PROPOSE in case["graph"],trace(s),"proposal evidence")
        t.same(PURE+"Hints" in case["graph"],trace(s),"producer coverage")
        t.same([m for m in active["order"] if m in {INPUT,REJECT,PROPOSE,AUDIT}],[INPUT],"positive order")
        t.same(sorted(n for n in case["graph"] if n.startswith("tests.framework.pure.")),[SITE],
               "old operation proof visible")
        t.need(PURE in case["graph"] and SITE in positive,"missing certificate or site")

    def charges(self,s):
        # Whole-module views overlap. On native, trace rules belong to refusal controls only.
        return {"reification":[SITE,INPUT],
                "coercions":[SITE,INPUT] if linear(s) else [FW+"Integral",FW+"IntegralRead",INPUT],
                "range-cases":[INPUT,SITE],
                "trace-rules":[PURE,REJECT]+([INPUT,PURE+"Hints",PROPOSE] if trace(s) else [])}

    def evidence(self,s,code):
        t.same(code,self.lean(s),"fixed application and challenges")
        t.same(code[INPUT].count(source(s)),1,"common operation proof")
        t.need(set(self.roots(s)) and len(self.roots(s))==len(set(self.roots(s))),"ambiguous evidence")
        budget={"signedProof":6,"turnProof":8} if linear(s) else {"regular":5,"wrap":9}
        t.need(all(f"{name}.cost = {cost}" in code[REJECT] for name,cost in budget.items()),
               "trace budget not checked")
        return dict(roles=endpoints(s),controls=controls(s),producer=proposals(s),
                    use="operation" if trace(s) else "controls-only",traceNodes=budget,
                    operationText=t.p.cov.digest(source(s).encode()),
                    obligationType=t.p.cov.digest(obligation(s).split("theorem obligation ",1)[1]
                                                  .split(":= by",1)[0].encode()))


runner=Certificate()
project,sources=runner.project,runner.sources
bind,approved=runner.bind,runner.approved
produce,check=runner.produce,runner.check
