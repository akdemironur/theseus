"""Construct the 38 public invalidation input versions in memory. No launcher or file I/O."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import PurePosixPath as Path
import re

D = "examples/deterministic/"
A = ["accumulation.hpp", "a/accumulator.hpp", "count.hpp"]
B = ["b/owner.hpp"]
HEADERS = [D + f for f in [*A, *B, "ab/both.hpp", "ba/both.hpp"]]
CASES = {
    "edit-a": "rename-binder move-site same-signature-operator reachable-definition different-import "
              "different-instance different-attribute flags transitive-include valid-substitute broken-substitute".split(),
    "edit-b": "rename-binder move-site add-local-and-charge change-layout change-destructor-or-exception "
              "transitive-include valid-substitute broken-substitute".split(),
}
POLICY = ("different-import", "different-instance", "different-attribute")
HISTORIES = ("independent", "chronological")
CC = D + "count.hpp"
ACC = D + "a/accumulator.hpp"
OWN = D + "b/owner.hpp"
BASE = {"A": (A, ["", "a"]), "B": (B, ["b"]),
        "AB": (["ab/both.hpp", *A, *B], ["ab", "", "a", "b"]),
        "BA": (["ba/both.hpp", *B, *A], ["ba", "", "a", "b"])}


def need(x, reason):
    if not x:
        raise ValueError(reason)


def digest(value):
    return sha256(value.encode("utf8")).hexdigest()


def identity(obj):
    return digest(json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False))


def edit(state, side, change):
    """Exactly one reviewed operator on the single canonical copy of each header."""
    result = deepcopy(state)
    code = result["files"]
    def replace(path, old, new):
        need(code[path].count(old) == 1 and old != new, "nonunique edit " + change + " in " + path)
        code[path] = code[path].replace(old, new)

    if change in POLICY:
        need(side == "A" and not result["policy"][change], "unavailable policy change")
        result["policy"][change] = True
    elif change == "flags":
        need(side == "A" and result["roots"] == ["", "a"], "unexpected include path")
        result["roots"] = ["a"]
    elif change.endswith("-substitute") or change == "transitive-include":
        # The link is tested with a real method body. Leave all unrelated edits in place.
        original, include, valid, broken = (
            ("value", "value + 1", "value + 0", "0") if side == "A" else
            ("ptr", "nullptr", "*(&ptr)", "  nullptr"))
        path = ACC if side == "A" else OWN
        before = {"original": original, "transitive-include": include, "valid-substitute": valid}[state["getter"]]
        after = {"transitive-include": include, "valid-substitute": valid, "broken-substitute": broken}[change]
        prefix = ("int" if side == "A" else "int*") + " get() const noexcept { return "
        replace(path, prefix + before + "; }", prefix + after + "; }")
        result["getter"] = change
    elif side == "A":
        if change == "rename-binder":
            replace(CC, "T key) {", "T needle) {")
            replace(CC, "*it == key", "*it == needle")
        elif change == "move-site":
            start = "template<class Iterator, class T>\nint hit_count("
            replace(CC, start, "\n" + start)
            replace(CC, "}\n\n// Materialize", "}\n// Materialize")
        elif change == "same-signature-operator":
            replace(CC, "return address != end.address;", "return address == end.address;")
        elif change == "reachable-definition":
            replace(CC, ") ++hits;", ") hits = hits + 1;")
        else:
            raise ValueError("unexpected A edit")
    elif change == "rename-binder":
        replace(OWN, "OwnerCell(int* initial) noexcept : ptr(initial)", "OwnerCell(int* start) noexcept : ptr(start)")
    elif change == "move-site":
        replace(OWN, "  void reset(", "\n  void reset(")
    elif change == "add-local-and-charge":
        replace(OWN, "    delete ptr;\n    ptr = replacement;",
                "    int* retired = ptr;\n    delete retired;\n    ptr = replacement;")
    elif change == "change-layout":
        replace(OWN, "  int* ptr;", "  int tag;\n  int* ptr;")
        replace(OWN, ") noexcept : ptr(", ") noexcept : tag(0), ptr(")
    elif change == "change-destructor-or-exception":
        replace(OWN, "~OwnerCell() noexcept { delete ptr; }", "~OwnerCell() noexcept {}")
    else:
        raise ValueError("unexpected B edit")
    need(identity(inputs(result)) != identity(inputs(state)), "unchanged effective input")
    return result


def inputs(state):
    # Only these fields are effective inputs. Derived metadata never makes a no-op count.
    return {k: state[k] for k in ("files", "roots", "policy")}


def native(state, unit):
    """Derive actual quote probes against the *same* six-file workspace in all units."""
    names, roots = BASE[unit]
    if len(unit) == 1:
        roots = state["roots"]
    roots = [(D + d).rstrip("/") for d in roots]
    files, probes, order = state["files"], [], []
    def walk(f):
        need(f not in order, "unsupported repeated header")
        order.append(f)
        for line in files[f].splitlines():
            if not line.lstrip().startswith("#") or line == "#pragma once":
                continue
            m = re.fullmatch(r'#include "(\w+\.hpp)"', line)
            need(m, "unreviewed include")
            for d in dict.fromkeys([str(Path(f).parent), *roots]):
                p = d + "/" + m[1]
                probes.append([f, p, p in files])
                if p in files:
                    walk(p)
                    break
            else:
                raise ValueError("unresolved include " + line)
    walk(D + names[0])
    need(order == [D + f for f in names], "unexpected include resolution")
    return dict(module="Inv" + unit, program="Pair.inv" + unit, source=order[0], roots=roots,
                library=True, declarations=True, order=order, probes=probes,
                digests={p: digest(files[p]) for p in order})


def risks(side, steps):
    notes = []
    if "same-signature-operator" in steps:
        notes.append("Position::operator!= now tests equality. Revoke object-count correctness. "
                     "The independently selected raw-pointer specialization still needs its own proof.")
    if "reachable-definition" in steps:
        notes.append("Rebuild the current signed hit assignment with the actual bound, locations and IDs.")
    if "move-site" in steps:
        notes.append("Rebind locations and compare exact retained reads, even if lookup keys agree.")
    if "add-local-and-charge" in steps:
        notes.append("Rebuild the saved local and closing lifetime. The one-field replacement branch costs "
                     "three slots, up from two. Do not transfer its layout-dependent cost proof.")
    if "change-layout" in steps:
        notes.append("OwnerCell now has two fields. Reprove initialization and cleanup, the physical tickets, "
                     "the slot budget and the caller's wide support before claiming an indexed link.")
    if "change-destructor-or-exception" in steps:
        notes.append("The destructor no longer disposes a live target. Reject the old cleanup postcondition "
                     "and reset null-arm proof, independently of getter behavior.")
    if steps and steps[-1] in ("transitive-include", "broken-substitute"):
        notes.append("Reject the old getter. Use the actual return on a live receiver as a counterexample "
                     "after supplying an inhabited state. A pointer observer confers no ownership.")
    return notes


def version(state, case, history, steps, prior):
    side = case[-1].upper()
    units = [native(state, name) for name in (side, "AB", "BA")]
    wide = side == "B" and "change-layout" in steps
    local = "add-local-and-charge" in steps
    getter = state["getter"]
    valid = getter in ("original", "valid-substitute")
    method = ACC if side == "A" else OWN
    get_line, = [i for i, text in enumerate(state["files"][method].splitlines(), 1)
                 if " get() const noexcept {" in text]
    spec = dict(case=case, history=history, edits=list(steps), predecessor=prior,
                input=identity(inputs(state)), files=dict(state["files"]), translations=units,
                policy=dict(state["policy"]), getter=getter, getterLine=get_line,
                wide=wide, savedLocal=local, risks=risks(side, steps))
    spec["lean"] = modules(side, state["policy"], getter, wide, local, steps)
    spec["importOrder"] = [u["module"] for u in units] + [
        n[:-5] for n in spec["lean"] if n != "InvImport.lean" or state["policy"]["different-import"]]
    spec["projections"] = dict(
        selected="Version.current",
        policy="Version.attempt",
        read="Version.observe",
        rejectOld="Version.rejectOld" if getter != "original" or wide else None,
        wrongReturn="Version.different" if not valid else None,
        observer="Version.method" if valid and not wide else None,
        client="Version.link" if valid and not wide else None)
    spec["production"] = dict(generated=True, compiled=False, bound=[], acceptance=False)
    if getter == "valid-substitute":
        strengthen(spec, side)
        spec["lean"]["InvOrders.lean"] = order_proof(side,wide)
        spec["lean"]["InvResolution.lean"] = resolution(spec)
        spec["importOrder"].extend(["InvOrders","InvResolution"])
        spec["projections"]["orders"] = ["Version.Ordered.At" + u + ".link" for u in ("AB","BA")]
        if wide:
            spec["projections"]["client"] = "Version.Ordered.AtB.link"
    elif not valid:
        spec["lean"]["InvNegative.lean"] = order_proof(side,wide,getter)
        spec["importOrder"].append("InvNegative")
        spec["projections"]["disagreement"] = [
            "Version.Ordered.At" + u + ".disagreement" for u in (side,"AB","BA")]
    elif steps:
        import b1_current
        b1_current.extend(spec, side, order_proof, OPEN)
    return spec


def generate(files, src, matrix):
    """files is one six-entry LF text map. src is the trusted source roster, matrix the frozen plan."""
    need(set(files) == set(HEADERS), "wrong source set")
    for path, data in files.items():
        need(type(data) is str and data.endswith("\n") and "\r" not in data and "\0" not in data
             and digest(data) == src["files"][path]["sha256"], "source identity " + path)
    row, = [r for r in matrix["rows"] if r["id"] == "invalidation"]
    need(row["applications"] == list(CASES) and row["edits"] == CASES and row["histories"] == list(HISTORIES)
         and row["arms"] == ["fresh", "span", "declaration", "effect"] and row["protocol"] == "ordered",
         "policy drift")
    for case, ordered in CASES.items():
        side = case[-1].upper()
        for history in HISTORIES:
            initial = dict(files=dict(files), roots=BASE[side][1].copy(),
                           policy=dict.fromkeys(POLICY, False), getter="original")
            base = version(initial, case, history, [], None)
            current, previous = initial, base["input"]
            yield base
            for index, name in enumerate(ordered):
                independent = history == "independent"
                current = edit(initial if independent else current, side, name)
                item = version(current, case, history, [name] if independent else ordered[:index+1],
                               base["input"] if independent else previous)
                previous = item["input"]
                yield item


# The following strings are proposed Lean source. Selection, typing and proof
# checking are mandatory later stages. Names and literals are from this module.
TICK = chr(96) * 2
NAMESPACE = """
namespace Version
open Theseus Theseus.Framework
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
"""
OPEN = NAMESPACE + "open Theseus.Library Theseus.Logic Theseus.Logic.Indexed Observers\n"
END = "end Version\n"


def bindings(side, wide, local, steps):
    owner, field, result, index = (("Accumulator", "value", "int ", 9) if side == "A" else
                                    ("OwnerCell", "ptr", "int *", 4))
    p = "Pair.inv" + side
    labels = p + "_declarations"
    agg = "AB" if side == "A" else "BA"
    other = agg[::-1]
    count = '(.free "hit_count") (some "int (const int *&, const int *const &, int)")'
    cleanup = '(.destructor "OwnerCell") (some "void () noexcept")'
    reset = '(.method "OwnerCell" "reset") (some "void (int *) noexcept")'
    query = f'(.method "{owner}" "get") (some "{result}() const noexcept")'
    # Pointer result spells "int *() const noexcept" without a space before ().
    root = count if side == "A" else reset
    missing = cleanup if side == "A" else count
    paths = "[[0,0]]" if side == "A" else ("[[0,0,1,0,0],[0,1,0]]" if local else "[[0,0,1,0,0]]")
    def pick(name, source, target):
        return f"def {name} := cpp_select% (select {source} {target})\n"
    body = f"""import Inv{side}
import InvAB
import InvBA
import BindingRead
import tests.framework.diagnostics.Site
{NAMESPACE}
open Theseus.Framework.Revalidate Theseus.Tests.Diagnostics

{pick("getter", labels, query)}{pick("parentDef", labels, root)}{pick("frontGetter", "Pair.inv" + agg + "_declarations", query)}{pick("backGetter", "Pair.inv" + other + "_declarations", query)}{pick("foreignDef", "Pair.inv" + agg + "_declarations", missing)}def part := cpp_select% (field {labels} "{owner}" "{field}")

def exp := DiagnosticSite.atExpr getter [0,0,0]
def site : DiagnosticSite.Bound getter {TICK}getter [0,0,0] 2 exp :=
  DiagnosticSite.bind getter {TICK}getter [0,0,0] 2 rfl rfl

def request : BindingRead.Request := ⟨parentDef.key,{index},{paths}⟩
def view := (BindingRead.read {p} request).get (by rfl)

theorem current :
    {p}.funcs[{index}]? = some parentDef.fn ∧
    {p}.funcs[2]? = some getter.fn ∧
    {p}.funcs.filter (·.name == getter.key) = [getter.fn] ∧
    frontGetter.fn = getter.fn ∧ backGetter.key = getter.key ∧
    backGetter.signature = getter.signature ∧
    part.slot = {int(wide)} ∧ part.layout.record.fields[part.slot]? = some part.field ∧
    (Binding.read {p} foreignDef.key).functions = [] ∧
    BindingRead.read {p} request = some view ∧
    view.locals.length = {1 + int(local)} :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem binders : BindingRead.substitution {p} request = view.substitution :=
  BindingRead.projected current.2.2.2.2.2.2.2.2.2.1

#print axioms current
#print axioms binders
"""
    if side == "A":
        tag = "==" if "same-signature-operator" in steps else "!="
        body += '''
def comparison := cpp_select% (select Pair.invA_declarations
  (.method "bounded::Position<int>" "operator!=") (some "bool (const Position<int> &) const"))
def objectCount := cpp_select% (select Pair.invA_declarations (.free "hit_count")
  (some "int (bounded::Position<int> &, const bounded::Position<int> &, int)"))

def callAtGuard (f : Func) : Option String := do
  let .expr (.call _ key _) ← (Occurrence.Node.stmt f.body).atPath [1,0] | none
  pure key

def comparisonSymbol (f : Func) : Option String := do
  let .expr (.binary _ op _ _) ← (Occurrence.Node.stmt f.body).atPath [0,0,0] | none
  pure op

theorem operatorBinding :
    Pair.invA.funcs[11]? = some objectCount.fn ∧
    callAtGuard objectCount.fn = some comparison.key ∧
    comparisonSymbol comparison.fn = some "SYMBOL" := ⟨rfl,rfl,rfl⟩

def hitExpr := DiagnosticSite.atExpr parentDef [1,1,0,1,0,0]
def hitSite : DiagnosticSite.Bound parentDef TICKparentDef [1,1,0,1,0,0] 9 hitExpr :=
  DiagnosticSite.bind parentDef TICKparentDef [1,1,0,1,0,0] 9 rfl rfl

def action : Expr → String
  | .unary _ op false _ => op
  | .binary _ op _ _ => op
  | _ => ""

theorem currentHit : action hitExpr = "HIT" := rfl

#print axioms operatorBinding
#print axioms currentHit
'''.replace("SYMBOL", tag).replace("TICK", TICK).replace("HIT", "=" if "reachable-definition" in steps else "++")
    else:
        body += "\n" + pick("cleanup", labels, cleanup)
        body += '''
def deleted (f : Func) : Bool :=
  match (Occurrence.Node.stmt f.body).atPath [0,0,0] with
  | some (.expr (.deleteObj _ false _)) => true
  | _ => false

theorem lifetimeBinding :
    Pair.invB.funcs[1]? = some cleanup.fn ∧
    (Pair.invB.funcs.filter (·.name == cleanup.key)) = [cleanup.fn] ∧
    deleted cleanup.fn = DELETE := ⟨rfl,rfl,rfl⟩

def startsLocal : Option Bool :=
  match (Occurrence.Node.stmt parentDef.fn.body).atPath [0,1,0] with
  | some (.stmt (.decl _ _)) => some true
  | some (.expr (.deleteObj _ false _)) => some false
  | _ => none

theorem currentTail : startsLocal = some LOCAL := rfl

#print axioms lifetimeBinding
#print axioms currentTail
'''.replace("DELETE", "false" if "change-destructor-or-exception" in steps else "true").replace(
            "LOCAL", "true" if local else "false")
    return body + END


def read_case(side, getter, wide):
    """One quantified expression claim. Negative versions state the actual different output."""
    wrong = getter in ("broken-substitute", "transitive-include")
    if side == "A":
        n = "3" if wrong else "n"
        args = "{m : Memory} {s : Accumulator.Site}" + ("" if wrong else " {n : Int}")
        hyps = f"(ready : Accumulator.Ready m s {n})"
        addr, owner = "s.loc", "Accumulator.cls"
        direct, phase = "ready.direct", "rfl"
        value = ("(.num 4)" if getter == "transitive-include" else "(.num 0)") if wrong else "(.num n)"
        proof = "  exact eval_read (Eval.member (ready.direct.self trivial) ready.field) (Method.slot ready.slot) (by simp)"
        if getter == "transitive-include":
            proof = ("  have fits : Fits ((3 : Int)+1) := by unfold Fits; decide\n"
                     "  refine Eval.add rfl (fun _ _ => rfl) ?_ Eval.lit fits\n") + proof
        if getter == "broken-substitute":
            proof = "  exact Eval.lit"
    else:
        q = "(some 7)" if wrong else "q"
        q_arg = "" if wrong else " {q : Unique.Point}"
        owner = '"OwnerCell"'
        if wide:
            args = "{m : Memory} {a f : Addr} {header image : Block}" + q_arg
            hyps = f'''(direct : Method.Direct m a header "OwnerCell") (live : header.phase = .live)
    (access : (Method.body "OwnerCell" a .none m).member (.loc a) part.field.id = .ok (.loc f))
    (slot : Slot m f image 0 (.ptr .int) .live (Unique.ptr {q}))'''
            addr, direct, phase = "a", "direct", "live"
            proof = ("  exact eval_read (Eval.member (direct.self trivial) access) "
                     "(Method.slot slot) (Unique.ptr_readable q)")
        else:
            args = "{m : Memory} {s : Unique.Site}" + q_arg
            hyps = f"(ready : OwnerDestroy.Ready m s {q})"
            addr, direct, phase = "s.loc", "(directB ready)", "rfl"
            proof = ("  exact eval_read (Eval.member ((directB ready).self trivial) (memberB ready))\n"
                     "    (Method.slot ready.field) (Unique.ptr_readable q)")
        value = "(Unique.ptr none)" if wrong else "(Unique.ptr q)"
        if wrong:
            proof = "  exact Eval.cast Eval.lit (by decide) rfl"
    memory = f"(Method.body {owner} {addr} .none m)"
    prop = f"Eval Pair.inv{side} exp {memory} {value} {memory}"
    call = f"Method.Observation Pair.inv{side} m {addr} getter.key .none {value}"
    use = "direct live access slot" if wide else "ready"
    return args, hyps, prop, proof, call, direct, phase, use, value


def read_base(side, description):
    args, hyps, prop, proof = description[:4]
    # Abstract the proof over precisely the current receiver readiness.
    abstract = re.sub(r"\((ready|direct|live|access|slot) :", r"(_\1 :", hyps)
    decl = re.sub(r"\((ready|direct|live|access|slot) :", lambda m:
                  m[0] if re.search(r"\b" + m[1] + r"\b", proof) else "(_" + m[1] + " :", hyps)
    return f"""import InvBinding
import Observers
{OPEN}
abbrev ReadVC := ∀ {args}, ∀ {abstract}, {prop}

theorem selectedRead {args}
    {decl} : {prop} := by
{proof}

class Solver (vc : Prop) : Prop where
  solve : vc

instance (priority := low) fallback : Solver ReadVC := ⟨@selectedRead⟩

#print axioms selectedRead
{END}"""


INSTALL = """import InvRead

namespace Version
instance (priority := 900) importedRead : Solver ReadVC := ⟨@selectedRead⟩
end Version
"""


def policy_source(policy):
    header = "import InvRead\n"
    change = ""
    if policy["different-import"]:
        header += "import InvImport\n"
    if policy["different-instance"]:
        change += "local instance (priority := high) localRead : Solver ReadVC := ⟨@selectedRead⟩\n"
    if policy["different-attribute"]:
        change += "attribute [local cpp_vc_rule] selectedRead\n"
    return header + NAMESPACE + f"""
{change}open Lean Meta in
run_cmd Lean.Elab.Command.liftTermElabM do
  let rules := (← labelled {chr(96)}cpp_vc_rule).toList
  let chosen ← synthInstance (mkApp (mkConst {TICK}Solver) (mkConst {TICK}ReadVC))
  logInfo m!"getter provider {{chosen}} with rules {{rules}}"

#cpp_probe_vc exp : ReadVC
theorem viaInstance : ReadVC := Solver.solve (vc := ReadVC)

theorem attempt : ReadVC := by
  unfold ReadVC
  first | cpp_apply_vc | exact viaInstance

#print axioms viaInstance
#print axioms attempt
{END}"""


def terminal(side, getter, wide, description):
    args, hyps, _, _, call, direct, phase, use, value = description
    old = side.lower()
    p = "Pair.inv" + side
    text = f"""import InvPolicy
import MaintenanceClient
{OPEN}
theorem lookup :
    {p}.funcs.find? (·.name == getter.key) = some
      ⟨getter.key,[⟨"this",.ptr (.record part.layout.owner),false⟩],part.field.ty,
       .seq [.block [.ret (some exp)]],true⟩ := rfl

theorem observe {args}
    {hyps} : {call} :=
  Method.observe {direct} (.inl {phase}) trivial (by rfl) lookup (attempt {use})

#print axioms lookup
#print axioms observe
"""
    if wide:
        text += """
theorem rejectOld : ¬ Selected b getter part := by
  intro chosen
  have bad : (1 : Nat) = 0 := chosen.slot
  contradiction

#print axioms rejectOld
"""
    elif getter != "original":
        text += f"""
def directMember (f : Func) : Option String :=
  match (Occurrence.Node.stmt f.body).atPath [0,0,0,0] with
  | some (.expr (.member info _ _)) => some info.atLoc
  | _ => none

theorem rejectOld : ¬ Selected {old} getter part := by
  intro chosen
  have changed : directMember getter.fn ≠ directMember {old}.fn := by decide
  exact changed (congrArg directMember chosen.fn)

#print axioms rejectOld
"""
    else:
        text += f"""
theorem bound : Selected {old} getter part :=
  ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

#print axioms bound
"""
    if getter in ("broken-substitute", "transitive-include"):
        promised = "(.num 3)" if side == "A" else "(Unique.ptr (some 7))"
        text += f"""
theorem different {args}
    {hyps} : {call} ∧ ({value} : Value) ≠ {promised} :=
  ⟨observe {use}, by intro eq; cases eq⟩

#print axioms different
"""
    elif not wide:
        if side == "A":
            text += """
theorem method : GoalA Pair.invA getter.key := by
  intro m site n support _
  exact lift (valid := Accumulator.Ready m site n) (fun γ => support.read)
    (fun ready => observe ready)
    (fun ready => ready.direct.runtime) (preserveA support)

theorem link (s : Accumulator.Site) (n : Int) (bounded : Accumulator.Bound n) :
    Maintenance.Twice Pair.invA getter.key s.loc (.num n)
      (fun γ => Accumulator.own γ s n) (fun m => Accumulator.Supports m s) := by
  apply Maintenance.twice
  intro m live γ i k vs
  exact method m s n live bounded γ i [0] _ vs k rfl
"""
        else:
            text += """
theorem method : GoalB Pair.invB getter.key := by
  intro m s h support
  exact lift (valid := OwnerDestroy.Ready m s (Unique.targetOf h)) (fun γ => support.read)
    (fun ready => observe ready)
    (fun ready => ready.field.runtime) (preserveB support)

theorem link (s : Unique.Site) (h : Unique.Holding) :
    Maintenance.Twice Pair.invB getter.key s.loc (Unique.ptr (Unique.targetOf h))
      (fun γ => tickets γ (OwnerDestroy.resources s h))
      (fun m => OwnerDestroy.Supports m s (Unique.targetOf h)) := by
  apply Maintenance.twice
  intro m live γ i k vs
  exact method m s h live γ i [0] _ vs k rfl
"""
        text += "\n#print axioms method\n#print axioms link\n"
    return text + END


def modules(side, policy, getter, wide, local, steps):
    desc = read_case(side, getter, wide)
    return {"InvBinding.lean": bindings(side, wide, local, steps),
            "InvRead.lean": read_base(side, desc),
            "InvImport.lean": INSTALL,
            "InvPolicy.lean": policy_source(policy),
            "InvLink.lean": terminal(side, getter, wide, desc),
            "InvPolicyAudit.lean": audit(policy)}

def audit(policy):
    provider = "localRead" if policy["different-instance"] else (
        "importedRead" if policy["different-import"] else "fallback")
    expected, forbidden = ("selectedRead", "viaInstance") if policy["different-attribute"] else (
        "viaInstance", "selectedRead")
    return f"""import InvLink

namespace Version
open Lean
run_cmd Lean.Elab.Command.liftCoreM do
  let body (n : Name) : CoreM Lean.Expr := do
    let info ← getConstInfo n
    let some proof := info.value? (allowOpaque := true) | throwError "missing proof {{n}}"
    return proof
  let via := (← body {TICK}viaInstance).getUsedConstants
  let read := (← body {TICK}attempt).getUsedConstants
  let executed := (← body {TICK}observe).getUsedConstants
  unless via.contains {TICK}{provider} && read.contains {TICK}{expected}
      && !(read.contains {TICK}{forbidden}) && executed.contains {TICK}attempt do
    throwError "wrong getter provider or rule"
end Version
"""


def once(text, old, new):
    need(text.count(old) == 1 and old != new, "unreviewed valid substitution")
    return text.replace(old, new)


def arithmetic():
    """The range comes from GoalA, never from a strengthened caller contract."""
    args, hyps, prop, read, call, direct, phase, use, value = read_case("A", "valid-substitute", False)
    hyps += " (range : Accumulator.Bound n)"
    added = once(prop, "(.num n)", "(.num (n+0))")
    proof = f"""  have fits : Fits (n+0) := by unfold Accumulator.Bound at range; unfold Fits; omega
  suffices {added} by
    simpa only [Int.add_zero] using this
  refine Eval.add rfl (fun _ _ => rfl) ?_ Eval.lit fits
{read}"""
    return args, hyps, prop, proof, call, direct, phase, use + " range", value


SUPPORT = """
theorem cellAddress {p : Program} {m : Memory} {a : Addr} {b : Block} {v : Value}
    {e : Expr} {cat : Cat} {loc : String}
    (slot : Slot m a b 0 (.ptr .int) .live v) (plain : b.arraySite = none)
    (read : Eval p e m (.loc a) m) :
    Eval p (.unary ⟨.ptr (.ptr .int),cat,loc⟩ "&" false e) m (.ptr a) m := by
  have addr : m.address (.loc a) = .ok (.ptr a) := by
    simp [Memory.address,slot.element,plain,Bind.bind,Except.bind,Pure.pure,Except.pure]
  intro k vs
  let i := Info.mk (.ptr (.ptr .int)) cat loc
  refine To.step (u := .live (.eval e :: .unary i "&" false :: k) vs m) rfl rfl ?_
  refine (read _ _).trans (Segment.one ?_ rfl)
  change [applyUnary i "&" false k (.loc a :: vs) m] = _
  simp [applyUnary,i,unaryOp,pop,Theseus.checked,addr,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem cellDesignate {m : Memory} {a : Addr} {b : Block} {v : Value}
    (slot : Slot m a b 0 (.ptr .int) .live v) (leaf : b.elements = none)
    (active : b.phase = .live) : m.designate (.ptr a) = .ok (.loc a) := by
  have born : (Phase.live == Phase.constructing) = false := rfl
  have running : (Phase.live == Phase.ended) = false := rfl
  simp [Memory.designate,Memory.deref,slot.element,active,leaf,born,running,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

#print axioms cellAddress
#print axioms cellDesignate

"""


def indirect(wide):
    """Address the live member itself. The stored pointer may be null."""
    args, hyps, prop, _, call, direct, phase, use, value = read_case("B", "valid-substitute", wide)
    if wide:
        access, slot = "access", "slot"
        hyps += ("\n    (plain : image.arraySite = none) (leaf : image.elements = none)"
                 " (active : image.phase = .live)")
        use += " plain leaf active"
        attrs = "plain", "leaf", "active"
    else:
        access, slot = "(memberB ready)", "ready.field"
        attrs = "rfl", "rfl", "rfl"
    addr = "a" if wide else "s.loc"
    plain, leaf, active = attrs
    proof = f"""  have stored := Method.slot (cls := "OwnerCell") (a := {addr}) (arg := .none) {slot}
  refine eval_read ?_ stored (Unique.ptr_readable q)
  refine Eval.dereference (cellAddress stored {plain} ?_) (cellDesignate stored {leaf} {active})
  exact Eval.member ({direct}.self trivial) {access}"""
    return args, hyps, prop, proof, call, direct, phase, use, value


def operations(side):
    if side == "A":
        return '''
def replacement : Expr → Option String
  | .binary _ "+" (.cast _ "LValueToRValue" (.member _ _ field)) (.lit _ 0) => some field
  | _ => none
'''
    return '''
def replacement : Expr → Option String
  | .cast _ "LValueToRValue" (.unary _ "*" false (.unary _ "&" false (.member _ _ field))) => some field
  | _ => none
'''


def strengthen(item, side):
    description = arithmetic() if side == "A" else indirect(item["wide"])
    source = item["lean"]
    source["InvBinding.lean"] = once(source["InvBinding.lean"], END, operations(side) + '''
theorem replaced : replacement exp = some part.field.id := rfl

#print axioms replaced
''' + END)
    source["InvRead.lean"] = read_base(side, description)
    # The extra hypothesis names are used by the proof and the observation.
    # The VC itself quantifies over premises whose proofs do not occur in its result.
    vc, rest = source["InvRead.lean"].split("theorem selectedRead ", maxsplit=1)
    for name in ("plain", "leaf", "active", "range"):
        vc = vc.replace("(" + name + " : ", "(_" + name + " : ")
    if side == "B":
        vc = once(vc, "abbrev ReadVC", SUPPORT + "abbrev ReadVC")
    source["InvRead.lean"] = vc + "theorem selectedRead " + rest
    link = terminal(side, "valid-substitute", item["wide"], description)
    if side == "A":
        link = once(link, "intro m site n support _", "intro m site n support range")
        link = once(link, "(fun ready => observe ready)", "(fun ready => observe ready range)")
    source["InvLink.lean"] = link
    item["projections"]["operator"] = "Version.replaced"
    item["risks"].append("Validate the selected binary +, both operand schedules and signed addition."
                         if side == "A" else
                         "Validate the nested pointer type, member address and designation. Never dereference the stored value.")



def selected(files, side, history, edit_name='valid-substitute'):
    """Render one requested edit, including its chronological inputs."""
    need(side in BASE and len(side) == 1 and history in HISTORIES, "unknown case")
    need(set(files) == set(HEADERS), "wrong source set")
    state = dict(files=dict(files), roots=BASE[side][1].copy(), policy=dict.fromkeys(POLICY, False),
                 getter="original")
    case = "edit-" + side.lower()
    path = CASES[case]
    need(edit_name in path, "unreviewed substitution")
    steps = path[:path.index(edit_name) + 1] if history == "chronological" else [edit_name]
    for change in steps:
        prior = identity(inputs(state))
        state = edit(state, side, change)
    return version(state, case, history, steps, prior)

def order_proof(side, wide, rejected=None, ordinary=False):
    A = side == "A"
    ty, owner, member, value, valty = ((".int","Accumulator","value","(.num x)","Int")
        if A else ("(.ptr .int)","OwnerCell","ptr","(Unique.ptr (Unique.targetOf x))","Unique.Holding"))
    total, align, offset = (4,4,0) if A else (16,8,8) if wide else (8,8,0)
    slots = "[(0,4),(8,8)]" if wide else f"[(0,{total})]"
    tagid = "  tagId : String\n" if wide else ""
    tagno = "  tag : Nat\n" if wide else ""
    tagfield = "⟨l.tagId,false,some ⟨s.tag,0⟩,0⟩," if wide else ""
    taghyps = """
  prior : s.root < s.tag
  next : s.tag < s.member
  flag : m.blocks[s.tag]? = some (some (OneField.member s.root 0 .int (.num 0)))""" if wide else ""
    tagrest = """
    (ownerKey s.tag,.owner .member .int 1) ::
    (cellKey ⟨s.tag,0⟩,.cell 0 .int .live (.num 0)) ::""" if wide else ""
    tagpreserve = """
    ok.prior,ok.next,keep _ _ ok.flag,""" if wide else ""
    q = 'none' if A else '(Unique.targetOf x)'
    rest = '[]' if A else 'Unique.payload x'
    needed = 'Accumulator.Bound x' if A else 'True'
    initial = f'''import InvLink
{OPEN}
namespace Ordered
open Theseus.Tests.Diagnostics
noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)

structure Names where
{tagid}  member : String

structure Site where
  id : String
  root : Nat
{tagno}  member : Nat

def Site.loc (s : Site) : Addr := ⟨s.root,0⟩
def Site.field (s : Site) : Addr := ⟨s.member,0⟩
def Site.header (s : Site) (l : Names) : Block :=
  {{ storage := .auto, size := 1, ty := some (.record "{owner}"), fill := .uninit, cells := ∅,
    localDecl := some s.id, recordBytes := {total},
    fields := [{tagfield}⟨l.member,false,some s.field,{offset}⟩] }}

abbrev image (s : Site) (v : Value) := OneField.member s.root {offset} {ty} v
structure Supports (l : Names) (s : Site) (x : {valty}) (m : Memory) : Prop where
  nz : s.root ≠ 0
  before : s.root < s.member
  header : m.blocks[s.root]? = some (some (s.header l)){taghyps}
  field : ∃ v, m.blocks[s.member]? = some (some (image s v))
  target : Unique.Target m {q}

def assets (s : Site) (x : {valty}) : Batch :=
  (cellKey s.field,.cell 0 {ty} .live {value}) ::
    (ownerKey s.root,.owner .auto (.record "{owner}") 1) ::
    (ownerKey s.member,.owner .member {ty} 1) ::{tagrest}
    {rest}

variable {{l : Names}} {{s : Site}} {{x : {valty}}} {{m : Memory}} {{γ : GName}}
structure Ready (l : Names) (s : Site) (x : {valty}) (m : Memory) : Prop where
  direct : Method.Direct m s.loc (s.header l) "{owner}"
  slot : Slot m s.field (image s {value}) 0 {ty} .live {value}

theorem read (ok : Supports l s x m) :
    heap γ m ∗ tickets γ (assets s x) ⊢ ⌜Ready l s x m⌝ := by
  simp only [assets,tickets]
  iintro ⟨H,F,-⟩
  have h : heap γ m ∗ ticket γ (cellKey s.field) (.cell 0 {ty} .live {value}) ⊢
      ⌜∃ b, Slot m s.field b 0 {ty} .live {value}⌝ := Indexed.agreement
  ihave %slot := h $$ [$H $F]
  ipureintro
  obtain ⟨b,hb⟩ := slot
  obtain ⟨v,hv⟩ := ok.field
  cases Option.some.inj (Option.some.inj (hb.present.symm.trans hv))
  have stored : v = {value} := hb.stored
  subst v
  exact ⟨⟨ok.nz,ok.header,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,hb.runtime⟩,hb⟩

theorem preserve (ok : Supports l s x m) : Supports l s x (Method.padded m 1) := by
  have keep : ∀ j b, m.blocks[j]? = some (some b) →
      (Method.padded m 1).blocks[j]? = some (some b) :=
    fun j _ h => ((kept m).same j (Array.getElem?_eq_some_iff.mp h).choose id).trans h
  obtain ⟨v,hv⟩ := ok.field
  exact ⟨ok.nz,ok.before,keep _ _ ok.header,{tagpreserve}
    ⟨v,keep _ _ hv⟩,ok.target.transport (fun j _ lt => (kept m).same j lt id)⟩

def Operation (p : Program) (key : String) (l : Names) : Prop :=
  ∀ {{s : Site}} {{x : {valty}}} {{m : Memory}}, {needed} → Ready l s x m →
    Method.Observation p m s.loc key .none {value}

theorem indexed {{p : Program}} {{key : String}} (op : Operation p key l)
    (ok : Supports l s x m) (bound : {needed}) :
    Open p key m s.loc {value} (fun γ => tickets γ (assets s x)) (Supports l s x) :=
  lift (valid := Ready l s x m) (fun γ => read (γ := γ) ok) (op bound)
    (fun r => r.direct.runtime) (preserve ok)

theorem twice {{p : Program}} {{key : String}} (op : Operation p key l)
    (s : Site) (x : {valty}) (bound : {needed}) :
    Maintenance.Twice p key s.loc {value} (fun γ => tickets γ (assets s x)) (Supports l s x) := by
  apply Maintenance.twice
  intro m ok γ i k vs
  exact indexed op ok bound γ i [0] _ vs k rfl

#print axioms indexed
#print axioms twice
'''
    if rejected is not None:
        import b1_negative
        prefix, separator, tail = initial.partition("def Operation ")
        need(separator and "def Operation " not in tail, "ambiguous receiver model")
        return b1_negative.proof(prefix, side, wide, rejected)
    result = initial
    if ordinary:
        result += """
def replacement : Expr → Option String
  | .cast _ "LValueToRValue" (.member _ _ field) => some field
  | _ => none
"""
    for unit in ([side] if wide else []) + ["AB","BA"]:
        p = "Pair.inv" + unit
        getter = "getter" if unit == side else "frontGetter" if unit[0] == side else "backGetter"
        tag = f'def tag := cpp_select% (field {p}_declarations "{owner}" "tag")\n' if wide else ''
        prefield = "tag.field," if wide else ""
        preid = "tag.field.id," if wide else ""
        current = f'''
namespace At{unit}
{tag}def dataField := cpp_select% (field {p}_declarations "{owner}" "{member}")
def names : Names := ⟨{preid}dataField.field.id⟩
def expr := DiagnosticSite.atExpr {getter} [0,0,0]

theorem layout :
    {p}.records.filter (·.name == "{owner}") = [dataField.layout.record] ∧
    dataField.layout.record.fields = [{prefield}dataField.field] ∧
    dataField.slot = {int(wide)} ∧ replacement expr = some names.member ∧
    Memory.layout {p}.records ({p}.records.length+1) dataField.layout.record.fields =
      .ok ⟨{total},{align},{slots}⟩ ∧
    {p}.funcs.filter (·.name == {getter}.key) = [{getter}.fn] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem refuse : ¬ Selected {side.lower()} {getter} dataField := by
  intro chosen
  have bad : replacement expr ≠ replacement {side.lower()}.expr := by decide
  apply bad
  unfold expr DiagnosticSite.atExpr
  rw [chosen.fn]
  rfl

theorem run : Operation {p} {getter}.key names := by
  intro s x m {"bound" if A else "_"} r
  have access : (Method.body "{owner}" s.loc .none m).member (.loc s.loc) names.member = .ok (.loc s.field) :=
    r.direct.inside.member (f := ⟨names.member,false,some s.field,{offset}⟩) rfl rfl
'''
        if ordinary:
            current = current[:current.index("theorem refuse")] + current[current.index("theorem run"):]
            current = current.replace("intro s x m bound r","intro s x m _ r")
        if unit == side:
            current += "  exact Version.observe r.direct rfl access r.slot" + ("" if ordinary else " rfl rfl rfl") + "\n"
        else:
            current += f"""  refine Method.observe (result := {ty}) (e := expr) r.direct (.inl rfl) trivial rfl rfl ?_
  have stored := Method.slot (cls := "{owner}") (a := s.loc) (arg := .none) r.slot
"""
            if ordinary:
                readable = "(by simp)" if A else "(Unique.ptr_readable _)"
                current += f"  exact eval_read (Eval.member (r.direct.self trivial) access) stored {readable}\n"
            elif A:
                current += f"""  have fits : Fits (x+0) := by unfold Accumulator.Bound at bound; unfold Fits; omega
  suffices Eval {p} expr (Method.body "{owner}" s.loc .none m)
      (.num (x+0)) (Method.body "{owner}" s.loc .none m) by simpa only [Int.add_zero] using this
  refine Eval.add rfl (fun _ _ => rfl) ?_ Eval.lit fits
  exact eval_read (Eval.member (r.direct.self trivial) access) stored (by simp)
"""
            else:
                current += """  refine eval_read ?_ stored (Unique.ptr_readable _)
  refine Eval.dereference (cellAddress stored rfl ?_) (cellDesignate stored rfl rfl)
  exact Eval.member (r.direct.self trivial) access
"""
        current += f'''
theorem link (s : Site) (x : {valty}) {"(bound : Accumulator.Bound x)" if A else ""} :
    Maintenance.Twice {p} {getter}.key s.loc {value}
      (fun γ => tickets γ (assets s x)) (Supports names s x) :=
  twice run s x {"bound" if A else "trivial"}

#print axioms layout
#print axioms refuse
#print axioms run
#print axioms link
end At{unit}
'''
        if ordinary:
            current = current.replace("#print axioms refuse\n","")
        result += current
    return result + "\nend\nend Ordered\n" + END

def resolution(spec):
    proposition = spec["lean"]["InvRead.lean"].split("abbrev ReadVC := ",1)[1].split("\n\ntheorem selectedRead",1)[0]
    registration = "attribute [local cpp_vc_rule] selectedRead" if spec["policy"]["different-attribute"] else ""
    return f'''import InvOrders
import InvPolicyAudit
{OPEN}
{registration}

#cpp_probe_vc exp : {proposition}

theorem resolved : {proposition} := by
  first | cpp_apply_vc | exact viaInstance

#print axioms resolved
{END}'''
