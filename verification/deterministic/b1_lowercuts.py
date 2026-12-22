"""One provider, selected independently at either required occurrence or actual argument cut."""
import b1_traces as t
from b1_projection import BASE,need,same

SELF = BASE+"b1_lowercuts.py"
SITE = "tests/framework/lowering/"
NS = "Theseus.Tests.Lowering.Comparison"
FW = "Theseus.Framework.Lower"
PATH = "tests.framework.lowering."
OP = "OrderRoute"
EVIDENCE = "OrderPath"
BAD = "OrderControls"
FINAL = "OrderAudit"
SITES = ["for-sum","for-find"]
ARMS = {"binding":["selection-reader","lowering-reader"],
        "lowering":["direct-simulation","checked-certificate"]}
PINS = {
    "tests/framework/lowering/Check.lean": "5703d577f47621590f9c62e028924d59c21fbc4d8e0cab3e05e84cd56c20c36d",
    "tests/framework/lowering/Controls.lean": "e0cd0372c6ad44775422845841399d54de3068c4b7dc656cba8b60635929178a",
    "tests/framework/lowering/Direct.lean": "2a8b171de0e7c0fa03770428fe89c437f905aa9ecbebd4a614f16421011ec163",
    "tests/framework/lowering/EntryCases.lean": "68ad42bae112047bf8a0d6a09396983906b26456c77822f25040b4e7bb89c34d",
    "tests/framework/lowering/EntryChecked.lean": "2941a5330373e61069a49cb922b5ee5c2ee4700c183f009178c0e826353a62fa",
    "tests/framework/lowering/EntryDirect.lean": "caa41e59887332f2b4a2c68c1cfca8712e0f290d7d4d3e0341c435d8fc0979dd",
    "tests/framework/lowering/ExitSites.lean": "9e21badc20d43f91b5749a5b4c57b3f1a0ed4e314db0d82ee623017fe42f0ed7",
    "tests/framework/lowering/Select.lean": "335b96c3b05cec02508addb842f0170b2bb96511bf2e0fe2a9cb01a95d360f98",
    "tests/framework/lowering/TickBinding.lean": "4c725fdc2e6e1263c30b69c9b7a201a0245e9ef1942c5c451deba5db3214d6a8",
    "tests/framework/lowering/Witness.lean": "dd480d94339c552669d93c0c0e50492b829f44f7f9ba1f2110c5a02469f292eb"
}


def cut(m,*spans):
    return t.read(SITE+m+".lean",*spans)+"\n"


def module(imports,body,entry=False):
    return t.imported(imports)+"namespace "+NS+"\nopen Framework Framework.Lower"+(
        " Framework.Lower.Entry" if entry else "")+"\n\n"+body+"\nend "+NS+"\n"


def ledger(f):
    return cut("Check",(7,9) if f=="sum" else (11,13))


def choose(f):
    return cut("Select",(9,10) if f=="sum" else (12,18))


def bind_goal(f):
    return f"""Realizes (some (observed ``program {f} {f}Row))"""


def binding(f,typed):
    pos = int(f=="find")
    reader = cut("TickBinding",(11,14),(33,41) if typed else (18,29),(46,48))
    route = (f"typed program ``program g {pos}" if typed else
             f"native ``program {f}Def {pos} {1-pos} g.loop.tick.lhs.decl")
    return module(["LowerTyped","LowerSource",FW+"Check","Theseus.Framework.SelectionMode"],
                  choose(f)+ledger(f)+reader+f"""
def answer (g : Fn) := {route}

theorem verdict :
    answer {f} = some (observed ``program {f} {f}Row) := rfl

def Realizes : Option (Lower.Read × Occurrence × String × String) → Prop
  | none => False
  | some (r,op,tick,lhs) =>
    Binding.read program r.decl.owner = ⟨{f}Def.key,[{f}Def.fn],false⟩ ∧
    r.decl = {f}.loop.init.decl ∧ {f}.loop.tick.lhs.decl = r.decl ∧
    {f}.bound field = true ∧
    Nonempty (Occurrence.At program ⟨``program,[{f}.forIndex,0,0]⟩ {f}Def.key {f}Def.signature r.position
      (.stmt (.decl {f}.loop.init.param {f}.loop.init.val.emit))) ∧
    Nonempty (Occurrence.At program r.useSite {f}Def.key {f}Def.signature r.position
      (.expr (.cast (intR r.castSite) "LValueToRValue" (.var (intL r.loadSite) r.decl.id)))) ∧
    Nonempty (Occurrence.At program ⟨``program,[{f}.forIndex,1,2,0]⟩ {f}Def.key {f}Def.signature r.position
      (.expr (.unary (intL tick) "++" false (.var (intL lhs) r.decl.id)))) ∧
    Nonempty (Occurrence.At program op {f}Def.key {f}Def.signature r.position
      (.expr (.var (intL lhs) r.decl.id)))

theorem realized : Realizes (answer {f}) := by
  rw [verdict]
  exact ⟨rfl,rfl,rfl,rfl,⟨⟨{f}Def,rfl,rfl,rfl,rfl⟩⟩,⟨⟨{f}Def,rfl,rfl,rfl,rfl⟩⟩,
    ⟨⟨{f}Def,rfl,rfl,rfl,rfl⟩⟩,⟨⟨{f}Def,rfl,rfl,rfl,rfl⟩⟩⟩

def Goal : Prop := {bind_goal(f)}

theorem verified : {bind_goal(f)} := by
  rw [← verdict]
  exact realized
""")


def mutation(f,casting):
    # The selected key is definitionally the typed key on these inputs.
    text = cut("Controls",(40,52),(59,71)) if casting else cut("Controls",(40,43),(54,66),(73,90))
    text = t.once(text,"sumOK.owner.trans name.symm","(show sumDef.key = sum.key from rfl).trans name.symm")
    return text if f=="sum" else text.replace("sum","find").replace("rejected rfl [1","rejected rfl [0")


def bad_binding(f,typed):
    other,pos = ("find",1) if f=="sum" else ("sum",0)
    wrong = (f"typed program ``program {f} {pos}" if typed else
             f"native ``program {f}Def {pos} {pos} {f}.loop.tick.lhs.decl")
    extra = "" if f=="sum" else cut("Controls",(25,32))+"""
theorem staleField : find.bound {field with id := "d8"} = false ∧
    member.field.id ≠ "d8" := ⟨rfl,by decide⟩
"""
    return module([OP],cut("TickBinding",(137,140))+f"""
theorem swapped :
    (swap {f} {other}.key).emit = {f}.emit ∧
    answer (swap {f} {other}.key) = none := ⟨rfl,rfl⟩

theorem displaced : {wrong} = none := rfl

"""+mutation(f,True)+extra)


def lower_goal(f):
    ty = "Int" if f=="sum" else "Addr"
    return f"""∀ (site : String) (x : {ty}) (m : Memory), m.inConstant = false → Flat m →
    (∀ n s, FromCall site ({f}Arg x) m n s →
      Steps program .all n (call site ({f}Arg x) m) (image site ({f}Arg x) m s) ∧
      Ledger.Walk program .all (call site ({f}Arg x) m) [] (image site ({f}Arg x) m s)) ∧
    ((∀ e, ¬ Reaches program .all (call site ({f}Arg x) m) (.final (.fault e))) →
      ∀ e n, ¬ FromCall site ({f}Arg x) m n (.afterBind (.final (.fault e)))) ∧
    (∀ Q : Int → Prop,
      (∀ z, Reaches program .all (call site ({f}Arg x) m) (.final (.normal z)) → Q z) →
      ∀ z n, FromCall site ({f}Arg x) m n (.afterBind (.final (.normal z))) → Q z)"""


def lowering(f,checked):
    sum_case = f=="sum"
    imports = ["LowerTyped","LowerSource","Theseus.Framework.SelectionMode",PATH+"EntryProof"]
    if checked:
        imports.append(FW+"Check")
        proof = ledger(f)+cut("Check",*((15,25),(42,43),(51,55)) if sum_case else
                                       ((27,40),(45,46),(57,61)))
        dispatch = cut("EntryChecked",(8,14),(16,16) if sum_case else (17,17))
    else:
        proof = cut("Direct",*((12,12),(15,21)) if sum_case else ((13,13),(23,29)))
        dispatch = cut("EntryDirect",*((7,7),(10,11)) if sum_case else ((8,8),(13,14))).replace("Direct.","")
    call = cut("EntryDirect",*((16,16),(19,24)) if sum_case else ((17,17),(26,31)))
    return module(imports,choose(f)+cut("Direct",(9,10))+proof+dispatch+call+f"""
def Goal : Prop := {lower_goal(f)}

theorem verified : {lower_goal(f)} := by
  intro site x m runtime flat
  refine ⟨fun _ _ h => {f}FromCall runtime flat h, ?_, ?_⟩
  · exact fun h e n => Entry.safe (site := site) (a := {f}Arg x) {f}Dispatch runtime flat h e n
  · exact fun Q h _ _ path => Entry.partialPost (Q := Q) {f}Dispatch runtime flat h path
""",True)


def path(f):
    if f=="sum":
        stores = cut("Witness",(20,24),(26,26),(32,34))
        passage = cut("ExitSites",(105,110),(120,127))
        installed = cut("EntryCases",(7,7))
        run = t.once(cut("EntryCases",(45,52)),"sumFromCall rfl (by simp [Flat]) path",
                     "(verified site 2 {} rfl (by simp [Flat])).1 _ _ path")
    else:
        stores = cut("Witness",(7,19),(25,25),(28,30),(61,65))
        passage = cut("ExitSites",(112,118),(120,121),(129,134)).replace(
            "Controls.atContinue","storeAt .right 74 (find.entry (findStore (.num 2)))")
        installed = cut("EntryCases",(9,17),(36,43))
        run = cut("EntryCases",(54,70))
        for v in ("(.num 2)",".uninit"):
            run = run.replace("findFromCall rfl (by simp [Flat,findCaller]) path",
                "(verified site ⟨1,0⟩ (findCaller "+v+") rfl (by simp [Flat,findCaller])).1 _ _ path",1)
    body = stores+cut("ExitSites",(8,103))+passage+installed+cut("EntryCases",(21,32))+run
    return module([OP,FW+"Control"],body.replace("Certificate.start d.fn start","Comparison.start d.fn start").replace("Certificate.start","start"),True)


def bad_lowering(f,checked):
    counterexample = cut("Controls",(130,140),(147,151),(170,186)).replace("find",f)
    # The accumulation body also has an update before the conditional return.
    if f=="sum":
        counterexample = counterexample.replace(".exec (sum.loop.stop.guard",
            ".exec (.eval (sum.loop.update.get (by decide)).emit) ::\n    .exec (sum.loop.stop.guard")
    counterexample = counterexample.replace("(throughContinue.simulate program (flatFind _))",
        "((travel_path "+f+"Passage.arrived).simulate program (flat"+f.capitalize()+" _))")
    counterexample = t.once(counterexample,"theorem naiveRetest",
        "set_option maxRecDepth 8192 in\ntheorem naiveRetest")
    counterexample = t.once(counterexample,"⟨.cons .again (.cons .skip .refl),rfl⟩",
        f"""⟨.cons .again (.cons .skip .refl),by
    have found : afterScopes.lookup {f}.loop.init.decl.id = .ok index :=
      {f}Passage.stores.induction
    unfold iVal
    rw [found]
    exact {f}Passage.stores.old⟩""")
    row = "" if checked else ledger(f)
    fault = cut("EntryChecked",(43,51) if f=="sum" else (38,41))
    return module([EVIDENCE,FW+"Check"],row+cut("Controls",(34,38)).replace("sum",f)+
        mutation(f,False)+fault+f"""
def atContinue := {f}Skip
def afterScopes := atContinue.leave.leave
def iVal (m : Memory) : Checked Value := do m.load (← m.lookup {f}.loop.init.decl.id)

set_option maxRecDepth 8192 in
theorem actualRetest :
    (∀ ord, travel ord 13 (bypass {f} {f}Skip) = some (1,resumed {f} {f}Test)) ∧
    iVal {f}Test = .ok (.num 2) :=
  ⟨{f}Passage.once,by
    have found : {f}Test.lookup {f}.loop.init.decl.id = .ok index := by
      unfold Memory.lookup
      rw [{f}Passage.stores.sameScopes]
      exact {f}Passage.stores.induction
    unfold iVal
    rw [found]
    exact {f}Passage.stores.new⟩

"""+counterexample,True)


def roots(row,f):
    if row=="binding":
        names = ["verdict","realized","verified","swapped","displaced","castRejected"]
        if f=="find":
            names += ["staleLayout","staleField"]
    else:
        names = [f+x for x in ("Simulation","Dispatch","FromCall","Passage","Run")]
        names += ["verified","naiveSteps","naiveRetest","actualRetest","appendSkipped","omittedOrder",
                  "incrementRejected","flatRejected","noIncrementAfterReturn"]
        names += ["noRoom"] if f=="sum" else ["nullReference","lateFault","fieldSurvives"]
        names += [FW+".Entry."+x for x in ("progress","safe","partialPost","failed")]
    return [n if "." in n else NS+"."+n for n in names]


def details(row,f,first):
    if row=="binding":
        used = "native,``selectionRead,``Occurrence.Node.atPath,``program_declarations" if first else "typed,``loweringRead"
        banned = "loweringRead" if first else "selectionRead,``Occurrence.Node.atPath,``program_declarations"
        return f"""
  let observe := [``{f},``{f}Row,``program,``answer,``keyed,``Binding.read,``{used}]
  let blocked := [``Fn.emit,``Tick.emit,``Certificate,``Algorithm.Checked,``{banned}]
  checkPass env [``verdict] (blocked ++ forbid) observe
  checkPass env [``swapped] ([``Certificate,``Algorithm.Checked,``{banned}] ++ forbid)
    [``answer,``swap,``{used}]
  checkPass env [``verified] (forbid ++ [``Certificate,``Algorithm.Checked])
    [``verdict,``realized,``Occurrence.At,``Fn.bound,``program_declarations,``{f}Def]
"""
    used = (f"``{f}Body" if first else
            f"``{f}OK,``{f}Selection,``Certificate.selected,``Algorithm.Checked,``selectionRead,``loweringRead,``Binding.Holds")
    blocked = ("[``Algorithm.Checked,``Certificate,``selectionRead,``loweringRead]" if first else
               f"[`{NS}.{f}Body]")
    return f"""
  let reflected := [``{f}Dispatch,``{f}FromCall,``Entry.simulate,``Entry.dispatch,``Entry.binding,
    ``Prefix.simulate,``Move.matches,``Theseus.invoke,``Step.invoke,``program,``{f}Def,``{used.removeprefix("``")}]
  let stop := forbid ++ {blocked}
  checkPass env [``verified] (stop ++ [``{f}Passage,``{f}Run,``naiveSteps]) (reflected ++ [``Entry.safe,``Entry.partialPost])
  checkPass env [``{f}Run] stop (reflected ++ [``verified,``{f}Simulation,``{f}Passage,
    ``travel_path,``continue_once,``return_skips,``Entry.extend])
  let nativeEntry := [``Entry.call,``Entry.image,``Theseus.invoke,``bindParam,``enterFunction,``Memory.bind]
  checkModules env [`tests.framework.lowering.EntryStart] (nativeEntry ++ emitter)
    [``Entry.prepare,``Entry.progress,``Entry.failed,``Entry.fresh,``Entry.aliasStore]
  let rejected ← try
    checkPass env [``{f}Def] [``program] []
    pure false
  catch ex =>
    let msg ← ex.toMessageData.toString
    unless msg.contains s!"depends on forbidden {{``program}}" do throw ex
    pure true
  unless rejected do throwError "accepted imported definition as reference"
"""


def audit(row,f,first,mods,s):
    names = roots(row,f)
    return module([BAD,"tests.framework.AuditModules"],
        "open Lean\n"+t.assumptions(names)+
        t.compare_type(NS+".verified",NS+".Goal")+f"""
set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let forbid := [`Theseus.Frontend,`Theseus.Machine,`Theseus.run,`Theseus.initial_sound]
  let emitter := [``Fn.emit,``Cmd.code,``Config.image,``Theseus.unwind,``Theseus.applyCast,
    ``Theseus.applyUnary,``Step,``Stmt,``program] ++ forbid
  checkModules env [`Theseus.Framework.Lower,`LowerTyped] emitter
    [``next,``Lower.runCmd,``exitPath,``Memory.reserveLocal,``Memory.initScalar,``Memory.load,
     ``Memory.member,``unaryOp,``binaryOp,``sum,``find]
  checkPass env {t.quoted(names)} forbid []
"""+details(row,f,first)+t.report(mods,s),row=="lowering")


def texts(row,site,arm):
    need(site in SITES and row in ARMS and arm in ARMS[row],"projection arguments")
    f = site[4:]
    first = arm==ARMS[row][0]
    if row=="binding":
        stage = {OP:binding(f,not first),BAD:bad_binding(f,not first)}
    else:
        stage = {OP:lowering(f,not first),EVIDENCE:path(f),BAD:bad_lowering(f,not first)}
    stage[FINAL] = audit(row,f,first,list(stage),dict(row=row,case=site,arm=arm))
    return stage
