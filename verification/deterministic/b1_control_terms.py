"""The six public preservation cuts. Exact judgments, dependency requirements and rejections."""
AP="Theseus.Applications."
LB="Theseus.Library."
FW="Theseus.Framework."
IX="Theseus.Logic.Indexed."
VR="Theseus.Logic.VerifiedMain"
REF,SEEK,INTEG=LB+"RefArray.",LB+"Search.",LB+"Integral."
SLOTS,DYN,SC,NUM=AP+"Slots.",AP+"Seek.",AP+"SeekClient.",AP+"Integral."
AUTO=FW+"Automatic."
BASE="Preserved."
INPUT,LINK,TEST,AUDIT="ControlInput","ControlBridge","ControlNegative","ControlAudit"
GATES=("owner-gate","list-gate")
INTEGRALS=("next-code","offset")
WITNESS="tests/framework/planner/GuardWitness.lean"


def full(prefix,words):
    return [prefix+w for w in words.split()]


def law(site):
    if site=="refs":
        return full(SLOTS,"size slot access methods original selected")
    if site=="search":
        return full(DYN,"selectedAt instantiatedAt genericAt")
    if site in INTEGRALS:
        return full(FW+"Integral.","Width.conversion Width.arithmetic_ok Reader.binary Reader.cast") + [
            NUM+("advance" if site=="next-code" else "adjust")]
    return full(BASE,"skipped unchanged evaluated")


def operation(site):
    if site=="refs":
        return [SLOTS+"implementation",*full(BASE,"numbersAll objectsAll exchange")]
    if site=="search":
        return [DYN+"implementationAt",*full(SC,"verifiedCursor verifiedPointer verifiedGuarded"),
                *full(BASE,"dynamicCursor dynamicPointer dynamicGuarded")]
    if site in INTEGRALS:
        return (full(NUM,"referenceSpec reachedMax")+[BASE+"referenceMax"] if site=="next-code" else
                full(NUM,"methodSpec reachedNegative")+[BASE+"negative25"])
    return full(BASE,"client verified witness disposal answer")


def controls(site):
    return {
        "refs":{"selection:changed-index":full(BASE,"indexShape changedIndex"),
                "selection:changed-capacity":full(BASE,"capacityShape changedCapacity")},
        "search":{"selection:changed-operator":full(BASE,"operatorShape changedOperator")},
        "next-code":{"proof:false-range":full(BASE,"falseRange")},
        "offset":{"proof:wrong-truth":full(BASE,"wrongTruth checkedTruth")},
        "owner-gate":{"proof:charged-skip":full(BASE,"charged wrong")},
        "list-gate":{"proof:lost-pop":full(BASE,"lost wrong")},
    }[site]


REF_INPUT="""import Theseus.Applications.Slots.Selected
import Theseus.Library.RefArray.Numbers
import Theseus.Library.RefArray.Objects
open Theseus Library.RefArray
namespace Preserved

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem numbersLinked : Header.Linked library numbers := by
  constructor <;> first | rfl | decide
theorem objectsLinked : Header.Linked library objects := by
  constructor <;> first | rfl | decide

theorem numbersAll (c : Selection) :
    Applications.Slots.Methods numbers (Applications.Slots.bindingFor c).template :=
  Applications.Slots.implementation numbersLinked c

theorem objectsAll (c : Selection) :
    Applications.Slots.Methods objects (Applications.Slots.bindingFor c).template :=
  Applications.Slots.implementation objectsLinked c
end Preserved
"""

REF_LINK="""import ControlInput
import Theseus.Library.RefArray.Implementation
import tests.framework.Slots

open Theseus Library.RefArray
namespace Preserved

/-- Exchange still requires the full matching exchange definition and a representation. -/
theorem exchange {p : Program} {d : Template} {s : Symbols} (ok : Matches p d s)
    {α : Type} (E : Element α) (ty : d.toTypeName = E.name) : Spec p d concrete E := by
  have h := Applications.Slots.original ok
  exact generic ty (representation d E) ⟨h.size,h.slot,h.atRef⟩ ok.shape ok.capacity ok.exchange

end Preserved
"""

REF_TEST="""import ControlInput
import ChangedIndex
import ChangedCapacity

open Theseus Library.RefArray Applications.Slots
namespace Preserved
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def literalIndex (fn : Option Func) : Option Int :=
  match fn.map Func.body with
  | some (.seq [.block [.ret (some (.binary _ _ _ (.lit _ z)))]]) => some z
  | _ => none

def literalSize (fn : Option Func) : Option Int :=
  match fn.map Func.body with
  | some (.seq [.block [.ret (some (.lit _ z))]]) => some z
  | _ => none

theorem indexShape (c : Selection) :
    literalIndex (badIndex.funcs.find? (·.name == (bindingFor c).template.slotFn)) = some 0 := by
  cases c <;> rfl

theorem capacityShape (c : Selection) :
    literalSize (badCapacity.funcs.find? (·.name == (bindingFor c).template.sizeFn)) = some 0 := by
  cases c <;> rfl

theorem changedIndex (c : Selection) (n : Applications.Slots.Names) :
    ¬ Checked badIndex (bindingFor c).template n := by
  intro ok
  have bad := indexShape c
  rw [ok.slot] at bad
  change (none : Option Int) = some 0 at bad
  cases bad

theorem changedCapacity (c : Selection) (n : Applications.Slots.Names) :
    ¬ Checked badCapacity (bindingFor c).template n := by
  intro ok
  have bad := capacityShape c
  rw [ok.size] at bad
  change some (Int.ofNat (bindingFor c).template.capacity) = some 0 at bad
  have eq := congrArg Int.toNat (Option.some.inj bad)
  change (bindingFor c).template.capacity = 0 at eq
  have lt := ok.capacity.1
  omega
end Preserved
"""

SEARCH_INPUT="""import Theseus.Applications.Seek.ImplementationAt
import Theseus.Applications.SeekClient.Public
import Theseus.Library.Search.Links

open Theseus Library.Search Applications.SeekClient
namespace Preserved

theorem guardedHeader : Header.Linked library guardedProgram := by
  constructor <;> first | rfl | decide

theorem dynamicPointer : Logic.VerifiedMain pointer (· = 1) (fun _ => False) :=
  pointerCaller (Applications.Seek.implementationAt linkPointer .int4)
theorem dynamicCursor : Logic.VerifiedMain cursor (· = 2) (fun _ => False) :=
  cursorCaller (Applications.Seek.implementationAt linkCursor .uint2)
theorem dynamicGuarded : Logic.VerifiedMain guardedProgram (· = 0) (fun _ => False) :=
  guardedCaller (Applications.Seek.implementationAt guardedHeader .uint4)
end Preserved
"""

SEARCH_TEST="""import ControlInput
import ChangedIncrement

open Theseus Library.Search Applications.Seek
namespace Preserved
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def firstUnary (fn : Option Func) : Option String :=
  match fn.map Func.body with
  | some (.seq [.block (.eval (.unary _ op _ _) :: _)]) => some op
  | _ => none

theorem operatorShape (c : Selection) :
    firstUnary (badOperator.funcs.find? (·.name == c.template.opInc)) = some "--" := by
  cases c <;> rfl

theorem changedOperator (c : Selection) (sites : Labels) (ids : Symbols) :
    ¬ @MatchesAt sites badOperator c.template ids := by
  intro ok
  have bad := operatorShape c
  rw [ok.inc] at bad
  change some "++" = some "--" at bad
  exact (by decide : some "++" ≠ some "--") bad
end Preserved
"""

INTEGRAL_TEST="""import ControlInput
import tests.framework.IntegralControls

namespace Preserved
open Theseus Logic Framework Library.Integral
theorem falseRange : ¬ Fits (2147483647+1) := by
  unfold Fits
  omega

theorem wrongTruth :
    (if (7 : Int) - 32 = -1 then (0 : Int) else 1) ≠ 0 := by decide

theorem checkedTruth {p : Program} (link : Header.Linked adjustment p)
    (c : Projection) (a : Addr) (g : Nat) {x n : Int} (valid : Fits (n-x)) :
    Output (Applications.Integral.operation.link link) (Applications.Integral.amount.link link)
      c a g x n (n-x) (if n-x = -1 then 0 else 1) := by
  fail_if_success
    have : Output (Applications.Integral.operation.link link) (Applications.Integral.amount.link link)
        c a g x n (n-x) (if n-x = -1 then 1 else 0) := by cpp_verify
  cpp_verify
end Preserved
"""


def gate(site,source):
    model,api,provider,value,wrong,ns=(
        ("Unique","OwnerRegistration","Owner",27,3,"GuardMove") if site=="owner-gate" else
        ("IntList","ChainCallerRegister","ChainAPI",39,76,"GuardPop"))
    start=source.index("private theorem fixed",source.index("namespace "+ns+"\n"))
    proof=source[start:source.index("#print axioms witness",start)]
    provider_term="Nodes" if provider=="ChainAPI" else provider
    return {
        INPUT:f"""import ControlProgram
import Theseus.Applications.{api}

namespace Preserved
open Theseus Library.{model} Framework Framework.Automatic

theorem client {{V : View}} (owners : Spec program V) :
    Complete program {value} := by
  cpp_client

variable {{α : Type}} {{L : Ledger α}} {{p : Program}} {{us ws : List α}}
  {{n d : Nat}} {{stop : Bool}} {{f : Expr}} {{v : Value}}

theorem skipped : Right L p us n stop f stop (boolean stop) us 0 := .short

theorem unchanged (cut : Right L p us n stop f stop v ws d) :
    d = 0 ∧ ws = us ∧ v = boolean stop := by
  cases stop <;> cases cut <;> exact ⟨rfl,rfl,rfl⟩

theorem evaluated (h : Expression L p us n f v ws d) :
    Right L p us n stop f (!stop) v ws d := .more h

end Preserved
""",
        LINK:f"""import ControlInput
import Theseus.Applications.{provider}

namespace Preserved
open Theseus Library.{model}

theorem header : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem verified : Logic.VerifiedMain program (· = {value}) (fun _ => False) :=
  (client (Applications.{provider_term}.implementation header)).verified
end Preserved
""",
        "ControlWitness":"""import ControlProgram
import Theseus.Library.Execution
import Theseus.Library.Unique.EventWitness

open Theseus Library AllocationTrace
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

namespace Preserved
"""+proof+"end Preserved\n",
        TEST:f"""import ControlBridge
import ControlWitness

namespace Preserved
open Theseus Logic Framework Framework.Automatic Library.{model}

theorem charged {{α : Type}} {{L : Ledger α}} {{p : Program}} {{us ws : List α}}
    {{n : Nat}} {{stop : Bool}} {{f : Expr}} {{v : Value}} :
    ¬ Right L p us n stop f stop v ws 1 :=
  fun h => Nat.one_ne_zero (unchanged h).1

theorem wrong : ¬ VerifiedMain program (· = {wrong}) (fun _ => False) := by
  fail_if_success
    have : ∀ {{V : View}}, Spec program V → Complete program {wrong} := by
      intro V owners
      cpp_client
  intro h
  cases Outcome.normal.inj (h.only witness)

theorem answer (r : Outcome) : OutcomeOf program r ↔ r = .normal {value} :=
  ⟨verified.only,fun h => h.symm ▸ witness⟩
""" + ("""
theorem lost : ¬ OutcomeOf program (.normal 76) := by
  intro h
  cases Outcome.normal.inj (verified.only h)
""" if site=="list-gate" else "")+"end Preserved\n"}


def modules(site,witness_source):
    if site in GATES:
        return gate(site,witness_source)
    if site=="refs":
        return {INPUT:REF_INPUT,LINK:REF_LINK,TEST:REF_TEST}
    if site=="search":
        return {INPUT:SEARCH_INPUT,LINK:"""import ControlInput
import tests.framework.SearchBody
import tests.framework.SearchInterface
import tests.framework.SearchClient
""",TEST:SEARCH_TEST}
    example=("""
theorem referenceMax :
    RefSpec incrementProgram "next_code" 2147483647 (-2147483648) (-2147483648) :=
  Applications.Integral.referenceSpec (x := 2147483647) (by unfold Fits; omega)
""" if site=="next-code" else """
theorem negative25 (c : Projection) (a : Addr) (g : Nat) :
    Output (operation.link methodLink) (amount.link methodLink) c a g 32 7 (-25) 1 :=
  methodSpec c a g (x := 32) (n := 7) (by unfold Fits; omega)
""")
    return {INPUT:"""import Theseus.Applications.ConversionLink
import Theseus.Applications.ConversionWitness

namespace Preserved
open Theseus Logic Framework Library.Integral Applications.Integral
"""+example+"end Preserved\n",TEST:INTEGRAL_TEST}


def checks(site):
    """Separate roots avoid hiding required dependencies in unrelated proofs."""
    execution=["Theseus.run","Theseus.initial_sound","Theseus.OutcomeOf","Theseus.Logic.adequacy"]
    if site in GATES:
        move=site=="owner-gate"
        provider=AP+("Owner" if move else "Nodes")+".implementation"
        body=(full(AP+"Owning.","get move cleanup")+[LB+"Unique.Spec",AUTO+"Local.literalInt"] if move else
              full(AP+"Lists.","pop discharge")+[LB+"IntList.Spec",AUTO+"Table.transact",AUTO+"Expression.negate"])
        common=full(AUTO,"Right.short Right.more Expression.gate Run.branch Run.inner")
        yield [BASE+"client"],execution+[provider,BASE+"witness"],body+common
        yield [BASE+"verified"],execution,[BASE+"client",BASE+"header",provider,AUTO+"Complete.verified"]
        yield full(BASE,"witness disposal"),[BASE+"client",VR,provider],[LB+"Execution.completed","Theseus.OutcomeOf"]
        yield [BASE+"charged"],[],[BASE+"unchanged"]
        yield [BASE+"wrong"],[],[VR+".only",BASE+"witness"]
        if not move:
            yield [BASE+"lost"],[],[BASE+"verified",VR+".only"]
    elif site=="refs":
        former=full(REF,"size slot access implementation operations algorithm")
        yield [SLOTS+"original"],execution+former+[REF+"library"],full(SLOTS,"methods size slot access")+[
            REF+"Layout",REF+"Handles",REF+"Snapshot",REF+"Handles.project",FW+"Sites.function","Theseus.Logic.Iter.Live.index","Theseus.Step"]
        for n in ["objectsAll","numbersAll"]:
            yield [BASE+n],execution+former,[SLOTS+"implementation",SLOTS+"selected",SLOTS+"args",
                FW+"layout",FW+"Layout.member",FW+"definition",FW+"Part.formal","Theseus.Step"]
        yield [BASE+"exchange"],execution+[REF+"operations",REF+"implementation"],[
            SLOTS+"original",REF+"generic",REF+"algorithm"]
        for who,shape,field in [("changedIndex","indexShape","slot"),("changedCapacity","capacityShape","size")]:
            yield [BASE+who],execution,[BASE+shape,SLOTS+"Checked."+field]
    elif site=="search":
        old=full(DYN,"generic implementation selected instantiated")
        yield [DYN+"implementationAt"],execution+old,[DYN+"genericAt",DYN+"selectedAt",DYN+"instantiatedAt",
            DYN+"locations",DYN+"MatchesAt",FW+"definition",FW+"Part.formal",FW+"Part.binding",
            FW+"Sites.function",DYN+"Operations.traverse","Theseus.Step"]
        for end,arg in (("Pointer","pointer"),("Cursor","cursor"),("Guarded","guarded")):
            caller=SC+arg+"Caller"
            yield [BASE+"dynamic"+end],execution+old+[SC+"verified"+end],[
                caller,DYN+"implementationAt",LB+"Search.Spec.framed"]
            yield [SC+"verified"+end],execution,[caller,DYN+"implementation"]
        yield [BASE+"changedOperator"],execution,[BASE+"operatorShape",DYN+"MatchesAt.inc"]
    else:
        ref=site=="next-code"
        width=FW+"Integral."
        body=NUM+("advance" if ref else "adjust")
        need=full(width,"Width.conversion Width.arithmetic_ok Width.integralCast Reader.cast Reader.binary")
        need+=["Theseus.Logic.Eval.cast","Theseus.Logic.Eval.binary","Theseus.convert","Theseus.arithmetic"]
        need+=([FW+"Definition.write",width+"Reader.scalar"] if ref else
               [FW+"Output.prove",width+"Reader.places",width+"toBool"])
        yield [body],execution,need
        yield [NUM+("referenceSpec" if ref else "methodSpec")],execution,[body,NUM+("referenceLink" if ref else "methodLink")]
        yield [BASE+("referenceMax" if ref else "negative25")],execution,[NUM+("referenceSpec" if ref else "methodSpec")]
        yield [NUM+("reachedMax" if ref else "reachedNegative")],[body,FW[:-1]],["Theseus.OutcomeOf","Theseus.initial_sound"]


def audit(site,texts,native_pairs):
    names=law(site)+operation(site)+[n for rows in controls(site).values() for n in rows]
    top="".join("import "+m+"\n" for m in [*texts,*native_pairs,"tests.framework.AuditParts"])
    top+="\nopen Lean Theseus Tests\nset_option maxHeartbeats 30000000\nset_option maxRecDepth 16384\n"
    for mod,current in native_pairs.items():
        top+=f"example : Preserved.{mod} = {current} := by rfl\n"
        if site in INTEGRALS and not mod.endswith("Main"):
            top+=f"example : Preserved.{mod}_declarations = {current}_declarations := by rfl\n"
    def lean_list(seq,quote):
        return "["+",".join(quote+s for s in seq)+"]"
    top+="run_cmd Lean.Elab.Command.liftCoreM do\n  let env ← getEnv\n"
    for roots,ban,require in checks(site):
        top+="  checkPass env "+lean_list(roots,"``")+" "+lean_list(ban,"`")+" "+lean_list(require,"``")+"\n"
    top+="  checkPass env "+lean_list(names,"``")+" [] []\n"
    measured=[INPUT,TEST]
    top+="  checkParts env "+lean_list(measured,"`")+" [] []\n"
    top+=f'  logInfo "checked preservation {site}"\n'
    return top+"".join("#print axioms "+n+"\n" for n in names)
