"""Extra source for current, direct-member getters. The other profiles are unchanged."""
def extend(item, side, order_proof, opens):
    wide = item["wide"]
    policy = item["policy"]
    stale = wide or any(policy.values()) or "change-destructor-or-exception" in item["edits"]
    active = [("fallback",100)]
    if policy["different-import"]:
        active.insert(0, ("importedRead",900))
    if policy["different-instance"]:
        active.insert(0, ("localRead",10000))
    rules = [("selectedRead",20000)] if policy["different-attribute"] else []
    expected = "["+",".join(f"(`Version.{n},{q})" for n,q in active)+"]"
    name,prio=(rules+active)[0]
    candidates=",".join(f"candidate original `Version.{n} {q}" for n,q in rules+active)
    scoped = ("attribute [local instance high] localRead\n" if policy["different-instance"] else "") + (
        "attribute [local cpp_vc_rule] selectedRead\n" if rules else "")
    original = "alpha" if side=="A" else "beta"
    p = "Pair.inv"+side
    other = "OwnerDestroy.dtorB" if side=="A" else "Accumulator.getDef"
    current = f'''import InvOrders
import InvPolicyAudit
import GetterPlan
{opens}
namespace Current
open GetterPlan Theseus.Framework.Revalidate

def original := {original}
def policy : Revalidate.Policy := ⟨[{candidates}],[],4⟩
def world := GetterPlan.env {p} part.field policy

section
{scoped}
open Lean Meta in
run_cmd Lean.Elab.Command.liftTermElabM do
  let t := mkApp (mkConst ``Solver) (mkConst ``ReadVC)
  let rules := (← labelled `cpp_vc_rule).toList
  let mut entries : List (Name × Nat) := []
  for it in (← SynthInstance.getInstances t) do
    let some n := it.val.constName? | throwError "unexpected instance expression"
    let some pr ← getInstancePriority? n | throwError "instance without priority"
    entries := (n,pr) :: entries
  let wanted : List (Name × Nat) := {expected}
  let chosen ← synthInstance t
  unless entries == wanted && chosen.constName? == some `Version.{active[0][0]}
      && rules == {"[`Version.selectedRead]" if rules else "([] : List Name)"} do
    throwError "wrong current rule or instance order {{rules}} {{entries}} {{chosen}}"
  unless (← getEnv).contains `Version.importedRead == {str(policy["different-import"]).lower()} do
    throwError "unexpected provider import"
  logInfo m!"getter rules {{rules}} before instances {{entries}}"
end

theorem winner : policy.choose (task original) = some (candidate original `Version.{name} {prio}) := rfl

theorem absent :
    (Binding.read {p} original.absent).functions = [] ∧
    (Binding.read {p} original.absent).constant = false := ⟨rfl,rfl⟩

def added := {{{p} with funcs := {p}.funcs ++ [{other}.fn]}}

theorem nowPresent : ¬ Plan.Matches (GetterPlan.env added part.field policy) (receipt original) := by
  apply staleAbsent
  intro eq
  have bad : 1 = 0 := congrArg List.length eq
  contradiction

def replaced := {{{p} with funcs := {p}.funcs.set 2 {{getter.fn with body := .skip}}}}

theorem changedKey :
    replaced.funcs[2]?.map Func.name = some getter.key ∧
    ¬ Plan.Matches (GetterPlan.env replaced part.field policy) (receipt original) := by
  refine ⟨rfl,staleBody ?_⟩
  intro eq
  have bad := congrArg (fun entry => entry.functions.head?.map Func.body) eq
  change some Stmt.skip = some original.data.fn.body at bad
  cases bad

/-- A repeated entry is still an observable change even if the winner agrees. -/
def repeated : Revalidate.Policy :=
  {{baseline original with rules := (baseline original).rules ++ (baseline original).rules}}

theorem changedTable :
    repeated.choose (task original) = (baseline original).choose (task original) ∧
    ¬ Plan.Matches (GetterPlan.env original.program original.data.member repeated) (receipt original) := by
  refine ⟨rfl,stalePolicy ?_⟩
  intro eq
  have bad : 2 = 1 := congrArg (fun q => q.rules.length) eq
  contradiction

#print axioms winner
#print axioms absent
#print axioms nowPresent
#print axioms changedKey
#print axioms changedTable
'''
    if stale:
        if wide:
            text = '''  intro ok
  have seen := ok.binds
  have bad : part.field.id = OwnerDestroy.ptrB.field.id := congrArg Param.id seen
  exact (by decide : part.field.id ≠ OwnerDestroy.ptrB.field.id) bad
'''
        elif any(policy.values()):
            text = '''  exact stalePolicy (by decide : policy ≠ baseline original)
'''
        else:
            text = '''  apply staleLifetime
  intro eq
  change Binding.read Pair.invB OwnerDestroy.dtorB.key =
    Binding.read Pair.b OwnerDestroy.dtorB.key at eq
  have bad : some false = some true :=
    congrArg (fun r => r.functions.head?.map deleted) eq
  cases bad
'''
        current += f'''
theorem invalid : ¬ Plan.Matches world (receipt original) := by
{text}
#print axioms invalid
'''
    else:
        current += f'''
theorem matching : Plan.Matches world (receipt original) :=
  ⟨settled _ _ _,rfl,rfl,rfl⟩

theorem recovered : Goal{side} {p} getter.key :=
  (carry source{side} getter part matching rfl rfl rfl).1
'''
        client = item["lean"]["InvLink.lean"].split("theorem link ",1)[1].split("#print axioms method",1)[0]
        current += "\ntheorem retained " + client.replace("exact method ", "exact recovered ") + '''
open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  let deps (n : Name) : CoreM (Array Name) := do
    let some proof := (← getConstInfo n).value? (allowOpaque := true) | throwError "missing {n}"
    return proof.getUsedConstants
  let result ← deps ``recovered
  unless (← deps ``retained).contains ``recovered && result.contains ``GetterPlan.carry
      && result.contains ``matching && !(result.contains ``Version.method)
      && (← deps ``GetterPlan.carry).contains ``Plan.Checked.use do
    throwError "missing checked application"

#print axioms matching
#print axioms recovered
#print axioms retained
'''
    current += "\nend Current\nend Version\n"
    item["lean"]["InvOrders.lean"] = order_proof(side,wide,ordinary=True)
    item["lean"]["InvCurrent.lean"] = current
    item["importOrder"].extend(["InvOrders","InvCurrent"])
    item["projections"]["orders"] = ["Version.Ordered.At"+u+".link" for u in ("AB","BA")]
    item["projections"]["plan"] = "Version.Current." + ("invalid" if stale else "matching")
    if wide:
        item["projections"]["client"]="Version.Ordered.AtB.link"
    elif not stale:
        item["projections"]["retained"]="Version.Current.retained"
    audit(opens, item, side, stale, rules+active)

def audit(opens, item, side, stale, table):
    wide = item["wide"]
    p = "Pair.inv"+side
    rows = ",".join(f"(`Version.{n},{q})" for n,q in table)
    text = f'''import InvCurrent
{opens}
namespace Current
open GetterPlan Theseus.Framework.Revalidate

theorem actualOrder :
    policy.rules.map (fun c => (c.law,c.priority)) = [{rows}] := rfl

theorem layoutRead :
    {p}.records.filter (·.name == original.data.owner) = [part.layout.record] ∧
    part.layout.record.fields.length = {2 if wide else 1} := ⟨rfl,rfl⟩

#print axioms actualOrder
#print axioms layoutRead
'''
    if wide:
        text += '''
theorem layoutReject : ¬ Plan.Matches world (receipt original) := by
  intro h
  have unequal : 2 = 1 := congrArg
    (fun t : (trace original).Inputs =>
      (t.2.1.head?.map (fun r : Record => r.fields.length)).getD 0) h.reads
  contradiction

#print axioms layoutReject
'''
    else:
        text += f'''
theorem sameBody : Binding.read {p} getter.key = original.data.call ∧
    ((trace original).capture world).1 = original.data.call := ⟨rfl,rfl⟩

#print axioms sameBody
'''
    if len(table)>1:
        text += '''
def flipped : Revalidate.Policy := {policy with rules := policy.rules.reverse}
def captured : Plan.Receipt Param (trace original) :=
  ⟨world.args,world.substitution,(trace original).capture world,(trace original).resolve world⟩

theorem changedOrder :
    Plan.Matches world captured ∧
    policy.choose (task original) = flipped.choose (task original) ∧
    ¬ Plan.Matches (GetterPlan.env world.program world.args flipped) captured := by
  refine ⟨⟨settled _ _ _,rfl,rfl,rfl⟩,rfl,?_⟩
  intro h
  have bad : flipped = policy := congrArg (fun t : (trace original).Inputs => t.2.2.2.1) h.reads
  exact (by decide : flipped ≠ policy) bad

#print axioms changedOrder
'''
    if not stale:
        root = "retained"
        required = ["Maintenance.twice","recovered","matching","GetterPlan.carry","GetterPlan.source"+side,
                    "Plan.Checked.use","Plan.Checked.revalidate","Plan.coverage","Observers.Selected.observe"]
        forbidden = ["Version.link","Version.method","Version.observe","Version.attempt","Version.selectedRead"]
    else:
        root = "Version.Ordered.AtB.link" if wide else "Version.link"
        required = ["Maintenance.twice","Version.observe","Version.attempt","Version.selectedRead"]
        forbidden = ["GetterPlan.carry","GetterPlan.source"+side,"Plan.Checked.use"]
    tick = chr(96)*2
    text += f'''
/- Follow proof dependencies within the named local and framework modules.
   This limited check is separate from kernel elaboration. -/
open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  let mut work := [{tick}{root}]
  let mut seen : NameSet := {{}}
  for _ in [:2000] do
    let n :: rest := work | break
    work := rest
    if seen.contains n then continue
    seen := seen.insert n
    if [`Version,`GetterPlan,`Maintenance,`Observers,`Theseus.Framework.Revalidate].any
        (fun pre => pre.isPrefixOf n) then
      let some body := (← getConstInfo n).value? (allowOpaque := true) | continue
      if body.hasSorry then throwError "unfinished declaration {{n}}"
      work := body.getUsedConstants.toList ++ work
  unless work.isEmpty do throwError "dependency bound exhausted"
  for n in [{','.join(tick+n for n in required)}] do
    unless seen.contains n do throwError "missing application dependency {{n}}"
  for n in [{','.join(tick+n for n in forbidden)}] do
    if seen.contains n then throwError "unexpected dependency {{n}}"
  logInfo m!"checked getter route {{{tick}{root}}}"

end Current
end Version
'''
    item["lean"]["InvAudit.lean"] = text
    item["importOrder"].append("InvAudit")
