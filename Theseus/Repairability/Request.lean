import Theseus.Repairability.Search
import Theseus.Repairability.Footprint

namespace Theseus.Repairability
open Lean (Json toJson fromJson?)

abbrev obj := Json.mkObj
abbrev field := Json.getObjValD
def str (j : Json) (k : String) := ((field j k).getStr?).toOption.getD ""

def fields (j : Json) (allowed : List String) : Except String Unit := do
  for (k,_) in (← j.getObj?).toList do
    unless allowed.contains k do throw s!"Unrecognized field {k}"

def resolve (src : Json) (name : String) : Except String String := do
  if name.isEmpty then throw "Empty function selector"
  let syms := (← (field src "included").getArr?).toList.filterMap fun info =>
    if ["key","qualified","signature"].any (fun k => str info k == name) then
      some (str info "key") else none
  let [sym] := syms.eraseDups
    | throw s!"Use one unambiguous imported function name, signature or key for {name}"
  return sym

def scalarType (t : Ty) := [.int,.uint,.bool,.long,.ulong,.uchar].contains t

def findFunction (p : Program) (key : String) (fp : Option Footprint := none) : Except String Func := do
  let [f] := p.funcs.filter (·.name == key)
    | throw s!"Missing or ambiguous translation for {key}"
  if isMethod p key || isVirtual key then throw s!"Expected a free or static function for {key}"
  unless scalarType f.result do throw s!"Expected integral result for {key}"
  for param in f.params do
    if fp.isNone then
      unless !param.isRef && scalarType param.ty do throw s!"Expected scalar values for {key}"
    else
      match param.ty with
      | .ptr t => unless !param.isRef && scalarType t do throw s!"Unsupported pointer in {key}"
      | t => unless scalarType t do throw s!"Expected integral cells for {key}"
  for region in (fp.getD {}).regions do
    let some param := f.params[region.arg]? | throw s!"Invalid memory argument for {key}"
    unless param.isRef || param.ty matches .ptr _ do throw s!"Region must use a pointer or reference in {key}"
  return f

def readCase (entry : Func) (j : Json) : Except String (List Int × Int) := do
  fields j ["args","expected","entry"]
  let args : List Int ← fromJson? (← j.getObjVal? "args")
  let want : Int ← fromJson? (← j.getObjVal? "expected")
  unless args.length == entry.params.length do throw "Case arity differs from entry signature"
  for n in args, param in entry.params do
    unless convert param.ty n == .num n do throw s!"Invalid argument {n} for {reprStr param.ty}"
  unless convert entry.result want == .num want do throw "Expected value out of range"
  return (args,want)

def testCase (symbol : String) (row : List Int × Int) : Interface.Test :=
  ⟨.live [.invoke ⟨.int,.prvalue,symbol⟩ symbol (List.range row.1.length)]
    (row.1.reverse.map Value.num) {},row.2⟩

structure Request where
  names : List String
  rows : List (List Int × Int)
  limits : Limits
  tests : List Interface.Test
  bound : Bool := false
  callers : List (Option String) := []
  domain : Option (List Act) := none
  memory : Option Footprint := none

def Request.view (r : Request) : Lens :=
  match r.memory with
  | none => scalarLens r.names
  | some fp => fp.lens r.names

private def optional [Lean.FromJson α] (j : Json) (k : String) (fallback : α) : Except String α :=
  match j.getObjVal? k with
  | .ok v => fromJson? v
  | .error _ => pure fallback

private def readMemory (spec : Json) : Except String (Option Footprint) := do
  let .ok mem := spec.getObjVal? "memory" | return none
  fields mem ["regions","raw"]
  let regions ← (← (field mem "regions").getArr?).toList.mapM fun j => do
    fields j ["arg","offset","count","read","write"]
    let r : Region := ⟨← fromJson? (field j "arg"), ← optional j "offset" 0, ← optional j "count" 1,
      ← optional j "read" true, ← optional j "write" false⟩
    unless (r.read || r.write) && r.count > 0 do throw "A region needs cells and read or write access"
    return r
  return some ⟨regions, ← optional mem "raw" false⟩

private def readDomain (spec : Json) (fp : Option Footprint) : Except String (Option (List Act)) := do
  let stores := (fp.getD {}).regions.any (·.write)
  let d ← if let .ok actions := spec.getObjVal? "actions" then do
      if (spec.getObjVal? "returns").isOk then throw "Choose either returns or actions"
      (← actions.getArr?).toList.mapM fun a => do
        fields a ["result","writes"]
        let xs : List Int ← fromJson? (field a "writes")
        unless stores == !xs.isEmpty do throw "Writes must match the memory declaration"
        return (← fromJson? (field a "result"), xs)
    else do
      if stores then throw "Declare actions for writable memory"
      let .ok vals := spec.getObjVal? "returns" | pure []
      let values : List Int ← fromJson? vals
      if values.isEmpty then throw "Expected nonempty returns"
      pure (values.map (·,[]))
  if d.isEmpty then
    if (spec.getObjVal? "actions").isOk then throw "Expected nonempty actions"
    return none
  unless d.eraseDups == d do throw "Expected distinct actions"
  return some d

def parse (p : Program) (symbol : String) (query : Json) : Except String Request := do
  let spec := field query "request"
  fields spec ["cases","bound","returns","memory","actions"]
  let fp ← readMemory spec
  let domain ← readDomain spec fp
  let selectors : List String ← fromJson? (field query "editable")
  let source := field query "source"
  let names ← if selectors.isEmpty && str query "mode" != "repairability" then do
      let all := (← (field source "included").getArr?).toList.map (str · "key")
      pure ((all.filter (· != symbol)).eraseDups)
    else selectors.mapM (resolve source)
  unless names.eraseDups == names && !names.isEmpty do throw "Select distinct editable functions"
  for name in names do
    let f ← findFunction p name fp
    unless (domain.getD []).all (fun v => convert f.result v.1 == .num v.1) do throw "Return out of range"
  let cases ← (← (field spec "cases").getArr?).toList.mapM fun j => do
    let name ← if (j.getObjVal? "entry").isOk then resolve (field query "source") (str j "entry")
      else pure symbol
    let entry ← findFunction p name
    return (name, ← readCase entry j)
  let rows := cases.map Prod.snd
  let callers := cases.map Prod.fst
  if rows.isEmpty then throw "Provide at least one labeled input"
  let mut prior : Std.HashMap Key Int := {}
  for (name,args,want) in cases do
    if let some other := prior[(name,args)]? then
      unless other == want do throw "Conflicting labels for one input"
    prior := prior.insert (name,args) want
  let lim : Limits := ⟨← fromJson? (field query "arity"), ← fromJson? (field query "depth"),
    ← fromJson? (field query "nodes")⟩
  let bound ← if (spec.getObjVal? "bound").isOk then fromJson? (field spec "bound") else pure false
  unless callers.contains symbol do throw "Include at least one case for the selected target"
  let multi := callers.any (· != symbol)
  if bound && str query "mode" != "repairability" then throw "Use bound with repairability"
  if bound && (multi || domain.isSome) then throw "Use bound with one entry and no return restriction"
  if str query "mode" == "requirements" && (multi || domain.isSome || fp.isSome) then
    throw "Information bounds need a single scalar entry and unrestricted integer replies"
  return ⟨names,rows,lim,cases.map (fun (name,row) => testCase name row),bound,
    if multi then callers.map (fun n => if n == symbol then none else some n) else [],domain,fp⟩

/-- Expand definitions in Spec rather than importing a proof library into
    the reviewed statement. The final theorem checks definitional equality. -/
def expand (text : String) :=
  (((text.splitOn "namespace Theseus.Repairability\n").getD 1 "").splitOn
    "end Theseus.Repairability").headD ""

def header := "import Imported\nimport Theseus.Behavior\n\nnamespace App\nopen Theseus\n" ++
  expand (include_str "Replace.lean") ++ expand (include_str "Call.lean") ++
  expand (include_str "Contract.lean")

private def boundaryText : Option Footprint → String
  | none => "def boundary := scalarLens editable\n"
  | some fp =>
    let terms := fp.regions.map fun r =>
      s!"⟨{r.arg}, {r.offset}, {r.count}, {r.read}, {r.write}⟩"
    expand (include_str "Footprint.lean") ++
      "def memory : Footprint := ⟨[" ++ String.intercalate ", " terms ++ "], " ++ toString fp.raw ++ "⟩\n" ++
      "def boundary := memory.lens editable\n"

def baseStatement (r : Request) : String :=
  let calls := if r.callers.isEmpty then "symbol" else "name"
  let entry := if r.callers.isEmpty then "def entry (row : List Int × Int)" else
    let names := r.callers.map (fun x => (x.map reprStr).getD "symbol")
    "def callers : List String := [" ++ String.intercalate ", " names ++
      "]\ndef entry (name : String) (row : List Int × Int)"
  let examples := if r.callers.isEmpty then "inputs.map entry" else
    "callers.zipWith entry inputs"
  header ++ "\ndef editable : List String := " ++ reprStr r.names ++
  "\ndef inputs : List (List Int × Int) := " ++ reprStr r.rows ++
  "\n" ++ entry ++ " : State × Int :=\n  let (args,expected) := row\n" ++
  "  (.live [.invoke ⟨.int,.prvalue," ++ calls ++ "⟩ " ++ calls ++ " (List.range args.length)]\n" ++
  "    (args.reverse.map Value.num) {},expected)\n" ++
  "def examples : Cases := " ++ examples ++ "\n" ++ boundaryText r.memory

def declaration (r : Request) : String :=
  match r.domain with
  | none => "def allowed (a : Act) := a.2 = []\n"
  | some d => "def domain : List Act := " ++ reprStr d ++ "\ndef allowed (a : Act) := a ∈ domain\n"

def statement (r : Request) : String :=
  baseStatement r ++ declaration r ++
  "def Claim (p : Program) : Prop := Impossible p editable examples boundary allowed\n" ++
  "end App\n"

end Theseus.Repairability
