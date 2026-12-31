import Theseus.Frontend.Import
import Theseus.Frontend.Enumerators
import Theseus.Terminal.Database

/-! Declaration selection in one Clang 22 translation unit.
The build driver owns input fingerprints. This module keeps declaration IDs
local to the dump, computes a closed projection, and delegates every executable
body and record to the regular header frontend. -/
namespace Theseus.Frontend.Project
open Lean (Json toJson)
open System

private abbrev Fields := List (String × Json)

private def fail {α} (message : String) (data : Fields := []) (status := "unsupported") : IO α :=
  throw <| IO.userError (Json.mkObj ([("status", .str status), ("message", .str message)] ++ data)).compress

private def num (j : Json) (k : String) := (field j k).getNat?.toOption.getD 0

private def location (f : Header.File) (j : Json) : Fields :=
  let (line,col) := f.source.bytes.foldl (fun (l,c) byte =>
      if byte == 10 then (l+1,1) else (l,c+1)) (1,1) 0
    (min f.source.bytes.size (num (position j) "offset"))
  [("file", .str f.absolute), ("line", toJson line), ("column", toJson col)]

private def direct (j : Json) := kind j == "CXXMethodDecl" && str j "storageClass" == "static"

private def body (j : Json) : Option Json :=
  (children j).find? fun n => ["CompoundStmt","CXXTryStmt","CoroutineBodyStmt"].contains (kind n)

private def argumentNames (params : List Json) (j : Json) : Array String := Id.run do
  let xs := (children j).filter (fun c => kind c == "TemplateArgument")
  let mut names := #[]
  for x in xs, i in [:xs.length] do
    if let .ok val := (field x "value").getInt? then
      -- Clang writes the signed interpretation of this bit pattern. In
      -- particular both true and UINT_MAX appear as -1 on this profile.
      let display := match params[i]?.map qual with
        | some "bool" => if val == 0 then "false" else "true"
        | some "int" | some "long" | some "long long" => toString val
        | some "unsigned int" => toString (val % 2^32)
        | some "unsigned long" | some "unsigned long long" => toString (val % 2^64)
        | _ => "?"
      names := names.push display
    else names := names.push (if (qual x).isEmpty then "?" else qual x)
  return names

private def arguments (params : List Json) (j : Json) : String :=
  let names := argumentNames params j
  if names.isEmpty then "" else "<" ++ String.intercalate ", " names.toList ++ ">"

private structure Decl where
  file : Header.File
  node : Json
  qualified : String
  owner : String

private def Decl.key (d : Decl) := str d.node "mangledName"

private def Decl.params (d : Decl) := (children d.node).filter (fun c => kind c == "ParmVarDecl")

private def Decl.suffix (d : Decl) : String :=
  let params := d.params.map qual ++ if flag d.node "variadic" then ["..."] else []
  let args := "(" ++ String.intercalate ", " params ++ ")"
  let sig := ((functionParts d.node).2.splitOn " noexcept").headD ""
  let cv := (sig.splitOn ")").getLast?.getD ""
  if cv.contains "[" then args else args ++ cv

private def Decl.signature (d : Decl) := d.qualified ++ d.suffix

private def Decl.fields (d : Decl) : Fields :=
  let params := d.params.map fun p =>
    Json.mkObj [("name", .str (str p "name")), ("type", .str (qual p)),
      ("spelling", field (field p "type") "qualType")]
  [("signature", .str d.signature), ("qualified", .str d.qualified), ("key", .str d.key),
   ("parameters", toJson params), ("result", .str (functionParts d.node).1.trimAscii.toString),
   ("static", toJson (direct d.node)), ("definition", toJson (body d.node).isSome),
   ("receiver", if direct d.node || d.owner.isEmpty then .null else .str d.owner),
   ("owner", .str d.owner), ("clangType", .str (qual d.node))] ++ location d.file d.node

private def normal (s : String) : String := Id.run do
  let mut text := (s.dropPrefix "::").toString
  for ty in ["unsigned char","unsigned int","unsigned long long","unsigned long","long long","int","bool","long","char"] do
    text := text.replace (ty ++ " const") ("const " ++ ty)
  -- Ignore whitespace around punctuation, never between two identifiers.
  -- In particular "unsigned int" and a type named "unsignedint" differ.
  let mut out := ""
  let mut gap := false
  let mut word := false
  for ch in text.toList do
    if ch.isWhitespace then
      gap := true
    else
      let next := ch.isAlphanum || ch == '_'
      if gap && word && next then out := out.push ' '
      out := out.push ch
      word := next
      gap := false
  return out

private def Decl.matches (d : Decl) (query : String) (implicitConst : Bool) :=
  let short := str d.node "name"
  [short, d.qualified].any fun n =>
    let sig := if implicitConst then (d.suffix.dropSuffix " const").toString else d.suffix
    [n, n ++ sig].any (fun s => normal s == normal query)

private abbrev Files := List (String × Header.File)

private structure Catalog where
  files : Files := []
  enumerators : Enumerators.Table := {}
  functions : Array Decl := #[]
  records : Array Decl := #[]
  startup : Array Decl := #[]
  typeNames : Array String := #[]
  contexts : Std.HashMap String (String × String) := {}
  templateParams : Std.HashMap String (List Json) := {}

-- Clang strips leading "./" on dependency output but prints it in AST locations.
private def origin? (files : Files) (path : String) : Option Header.File :=
  files.lookup path <|> files.lookup ((path.dropPrefix "./").toString)

private structure Origins where
  last : String
  byId : Std.HashMap String String := {}

private def advance (last : String) (p : Json) : String :=
  (field p "file").getStr?.toOption.getD last

/-- Clang elides a repeated file even across sibling declarations. Replay
    its location order, including the spelling and expansion of a macro.
    Do not infer an absent file from the enclosing class. An instantiation
    can supply a second definition from a different file. -/
private def locations : Nat → Origins → Json → Check Origins
  | 0, _, _ => throw "location nesting limit"
  | n+1, state, j => do
    let range := field j "range"
    let mut state := state
    let mut first := true
    for loc in [field j "loc",field range "begin",field range "end"] do
      if loc.isNull then continue
      let last := advance (advance (advance state.last loc) (field loc "spellingLoc"))
        (field loc "expansionLoc")
      state := {state with last}
      if first && !(str j "id").isEmpty && (kind j).endsWith "Decl" then
        state := {state with byId := state.byId.insertIfNew (str j "id") last}
      first := false
    let xs := (field j "inner").getArr?.toOption.getD #[]
    xs.foldlM (locations n) state

/-- A specialization's declaration and its body can live in different
    headers. In particular, never inherit the template's origin in preference
    to an explicit location on the instantiated method. -/
private def visit (files : Files) (origins : Origins) : Nat → Header.File → String → String →
    List Json → Catalog → Json → Check Catalog
  | 0, f, _, _, _, _, j => f.source.reject j "declaration nesting limit"
  | depth+1, f, scope, owner, params, cat, j => do
    let path := origins.byId.getD (str j "id") (str (position j) "file")
    let some f := if path.isEmpty then some f else origin? files path | return cat
    let name := str j "name"
    let mut cat := cat
    let mut scope := scope
    let mut owner := owner
    let mut params := cat.templateParams.getD (str j "id") params
    -- Out-of-line definitions live in the lexical scope of their definition
    -- in the dump. The parent context ID names the actual declaring scope.
    let parent := str j "parentDeclContextId"
    if !parent.isEmpty then
      let (parentScope, cls) := cat.contexts.getD parent ("(unresolved)::", "")
      scope := parentScope
      owner := cls
    match kind j with
    | "NamespaceDecl" =>
      scope := scope ++ (if name.isEmpty then "(anonymous)" else name) ++ "::"
      cat := {cat with contexts := cat.contexts.insert (str j "id") (scope,owner)}
    | "LinkageSpecDecl" | "FriendDecl" => pure ()
    | "EnumDecl" =>
      if owner.isEmpty then return cat
      return {cat with enumerators := Enumerators.collect cat.enumerators j}
    | "TypeAliasDecl" | "TypedefDecl" =>
      return {cat with typeNames := cat.typeNames.push (scope ++ name)}
    | "VarTemplateDecl" => pure ()
    | "FileScopeAsmDecl" | "VarDecl" | "VarTemplateSpecializationDecl" =>
      -- A class may define an inline static with a dynamic initializer. The
      -- initializer runs outside main even when main never mentions the class.
      if !flag j "isImplicit" &&
          (owner.isEmpty && str j "storageClass" != "extern" || !parent.isEmpty ||
           flag j "inline" || !(children j).isEmpty) then
        return {cat with startup := cat.startup.push ⟨f,j,scope ++ name,owner⟩}
      return cat
    | "FunctionTemplateDecl" | "ClassTemplateDecl" =>
      params := (children j).filter fun c =>
        ["TemplateTypeParmDecl","NonTypeTemplateParmDecl","TemplateTemplateParmDecl"].contains (kind c)
      -- An explicit specialization may have only a stub under the template.
      -- Recover the parameter types at its later definition using that ID.
      for c in children j do
        if (field c "loc").isNull && !(str c "id").isEmpty then
          cat := {cat with templateParams := cat.templateParams.insert (str c "id") params}
    | "ClassTemplateSpecializationDecl" | "CXXRecordDecl" =>
      if !flag j "isImplicit" && !(field j "loc").isNull then
        cat := {cat with typeNames := cat.typeNames.push (scope ++ name ++ arguments params j)}
      unless flag j "completeDefinition" do return cat
      owner := scope ++ name ++ arguments params j
      cat := {cat with records := cat.records.push ⟨f,j,owner,owner⟩}
      scope := owner ++ "::"
      cat := {cat with contexts := cat.contexts.insert (str j "id") (scope,owner)}
      params := []
    | "FunctionDecl" | "CXXMethodDecl" =>
      if (str j "mangledName").isEmpty || flag j "isImplicit" || (field j "loc").isNull then
        return cat
      -- Clang omits storageClass on a separate definition of a static
      -- member. Inherit only from the exact previous declaration.
      let inherited := kind j == "CXXMethodDecl" && !parent.isEmpty &&
        cat.functions.any (fun prev => str prev.node "id" == str j "previousDecl" &&
          prev.owner == owner && prev.key == str j "mangledName" && direct prev.node)
      let j := if inherited then j.setObjVal! "storageClass" (.str "static") else j
      let d : Decl := ⟨f,j,scope ++ name ++ arguments params j,owner⟩
      if (children j).any fun c => ["ConstructorAttr","DestructorAttr"].contains (kind c) then
        cat := {cat with startup := cat.startup.push d}
      return {cat with functions := cat.functions.push d}
    | _ => return cat
    return ← (children j).foldlM (visit files origins depth f scope owner params) cat

private def Catalog.group (cat : Catalog) (key : String) :=
  cat.functions.toList.filter (·.key == key)

private def Catalog.candidates (cat : Catalog) : List Decl := Id.run do
  let mut keys := []
  let mut out := #[]
  for d in cat.functions do
    if keys.contains d.key then continue
    keys := d.key :: keys
    let found := (cat.group d.key).find? (fun x => (body x.node).isSome)
    out := out.push (found.getD d)
  return out.toList

private def choices (ds : List Decl) : Fields :=
  [("candidates", toJson (ds.map (fun d => Json.mkObj d.fields)))]

private def choose (candidates : List Decl) (query : String) : IO Decl := do
  let exact := candidates.filter (·.matches query false)
  let found := if exact.isEmpty then candidates.filter (·.matches query true) else exact
  if found.length > 1 then
    fail s!"Ambiguous declaration {query}. Select a qualified signature." (choices found) "ambiguous"
  if let [d] := found then
    if (body d.node).isSome then return d
  let name := (((query.splitOn "(").headD "").splitOn "::").getLast?.getD ""
  fail s!"No concrete definition for {query}. Supply a compiled caller or selector that includes the header and instantiates the desired specialization."
    (choices (candidates.filter fun d => str d.node "name" == name)) "missing_input"

private def occurrence (enums : Enumerators.Table) (d : Decl) (path : String) (j : Json) : Json :=
  let f := d.file
  let r := field j "range"
  let first := field r "begin"
  let a := if (field first "expansionLoc").isNull then first else field first "expansionLoc"
  let stop := field r "end"
  let b := if (field stop "expansionLoc").isNull then stop else field stop "expansionLoc"
  let bytes := f.source.bytes.extract (num a "offset") (num b "offset" + num b "tokLen")
  let accuracy := if !(field first "expansionLoc").isNull || !(field stop "expansionLoc").isNull
    then "macro_expansion" else "source"
  let facts : Fields := match Enumerators.resolve? enums j with
    | none => []
    | some c => [("enumerator", Json.mkObj [
        ("name", .str c.name), ("type", .str c.ty), ("value", toJson c.value)])]
  Json.mkObj <| facts ++ [("path", .str path), ("key", .str d.key), ("signature", .str d.signature),
    ("kind", .str (kind j)), ("opcode", field j "opcode"),
    ("accuracy", .str accuracy), ("expression", toJson (String.fromUTF8? bytes))] ++ location f j

private def occurrences (enums : Enumerators.Table) (d : Decl) : Nat → String → Json → List Json
  | 0, _, _ => []
  | n+1, path, j =>
    let xs := (children j).zipIdx.flatMap fun (child,i) => occurrences enums d n s!"{path}.{i}" child
    if (field (position j) "offset").isNull then xs else occurrence enums d path j :: xs

private inductive Need where
  | function (key : String)
  | layout (name : String)

private abbrev Chain := List Json

private def note (f : Header.File) (j : Json) (kind name : String) :=
  Json.mkObj ((kind, Json.str name) :: location f j)

private def typeStem (s : String) :=
  let s := ((s.replace "*const" "*").splitOn "[").headD ""
  let s := s.trimAscii.dropPrefix "const "
  (s.dropEndWhile (fun c => c.isWhitespace || c == '*' || c == '&')).toString

/-- The legacy type reader resolves short record spellings by unique suffix.
    Resolve against the whole user catalog *before* dropping records. Otherwise
    an unused parameter T& can silently acquire some other namespace's T. -/
private def layoutFor (cat : Catalog) (f : Header.File) (chain : Chain) (j : Json) :
    IO (Option String) := do
  let spelling := if ["FunctionDecl","CXXMethodDecl"].contains (kind j) then
    (functionParts j).1 else qual j
  let ty := typeStem spelling
  if ty.isEmpty || ["void","unsigned char","uint8_t","std::uint8_t",
      "int","int32_t","std::int32_t","bool","unsigned int","uint32_t","std::uint32_t",
      "long","long long","int64_t","std::int64_t","ptrdiff_t","std::ptrdiff_t",
      "unsigned long","unsigned long long","uint64_t","std::uint64_t",
      "size_t","std::size_t","__size_t","float","double"].contains ty then
    return none
  let suffixMatch := fun name : String => name == ty || name.endsWith ("::" ++ ty)
  let some r := cat.records.find? (fun r => suffixMatch r.qualified) | return none
  let candidates := (cat.typeNames.toList.filter suffixMatch).eraseDups
  if candidates.length > 1 then
    fail s!"Ambiguous record type '{ty}' at {f.source.loc j}. Qualify the type in the source."
      [("chain", toJson (chain ++ [note f j "type" ty])), ("types",toJson candidates)]
  return some r.qualified

/-- The regular statement reader takes one source for the entire body.
    A textually included statement can instead carry offsets into another
    file. Macro expansions are anchored at their expansion location. -/
private def checkBodyOrigin (cat : Catalog) (d : Decl) (chain : Chain) : Nat → Json → IO Unit
  | 0, _ => fail "Body nesting limit" [("chain", toJson chain)]
  | n+1, j => do
    for pos in [field j "loc", field (field j "range") "begin", field (field j "range") "end"] do
      let loc := if (field pos "expansionLoc").isNull then pos else field pos "expansionLoc"
      let path := str loc "file"
      if !path.isEmpty && (origin? cat.files path).map (·.absolute) != some d.file.absolute then
        fail s!"Body of {d.signature} spans files. Cannot assign {path} offsets to {d.file.absolute}."
          [("chain",toJson chain), ("location",loc)]
    for c in children j ++ filler j do checkBodyOrigin cat d chain n c

private def references (cat : Catalog) (f : Header.File) (chain : Chain) :
    Nat → Json → IO (List (Need × Chain))
  | 0, _ => fail "dependency nesting limit" [("chain", toJson chain)]
  | n+1, j => do
    if kind j == "StaticAssertDecl" then return []
    let mut needs := []
    -- A sized compiler-selected delete can delegate to a user replacement
    -- of *unsized* delete, even if their IDs and signatures differ.
    if ["CXXNewExpr","CXXDeleteExpr"].contains (kind j) then
      let replacement := cat.functions.any fun d =>
        ["operator new","operator new[]","operator delete","operator delete[]"].contains
          (str d.node "name")
      let member := ["operatorNewDecl","operatorDeleteDecl"].any fun k =>
        !(field j k).isNull && kind (field j k) != "FunctionDecl"
      if member || replacement then
        fail s!"User allocation or deallocation at {f.source.loc j} requires a model"
          [("chain", toJson (chain ++ [note f j "use" (kind j)]))]
    let ref := field j "referencedDecl"
    if kind ref == "VarDecl" && cat.startup.any (fun g => str g.node "id" == str ref "id") then
      fail s!"Unmodeled global '{str ref "name"}' at {f.source.loc j}"
        [("chain",toJson (chain ++ [note f j "use" (str ref "name")]))]
    let member := str j "referencedMemberDecl"
    let useFn := ["FunctionDecl","CXXMethodDecl"].contains (kind ref)
    if useFn || !member.isEmpty then
      let id := if useFn then str ref "id" else member
      let name := str (if useFn then ref else j) "name"
      let path := chain ++ [note f j "use" name]
      if let some d := cat.functions.find? (fun d => str d.node "id" == id) then
        needs := [(.function d.key, path)]
      else if let some r := cat.records.find? fun r => (children r.node).any
          (fun m => ["FieldDecl","CXXDestructorDecl"].contains (kind m) && str m "id" == id) then
        needs := [(.layout r.qualified, path)]
      else if useFn && name == "memcpy" &&
          (qual ref == "void *(void *, const void *, size_t)" ||
           qual ref == "void *(void *, const void *, unsigned long)") then
        pure ()
      else fail s!"Unresolved declaration {name} at {f.source.loc j}" [("chain", toJson path)]
    if let some ty ← layoutFor cat f chain j then needs := (.layout ty, chain) :: needs
    let nested ← (children j ++ filler j).mapM (references cat f chain n)
    return needs ++ nested.flatten

private structure Closure where
  funcs : Array Decl := #[]
  directRows : Array Decl := #[]
  layouts : Array Decl := #[]
  paths : Array (Decl × Chain) := #[]

/-- Keep every field, initializer, constructor and destructor. Filter only
direct methods, using the actual IDs after all call edges have been visited. -/
private def projectLayout (r : Decl) (keys : List String) : Check Decl := do
  let j := r.node
  let mut aliases := #[]
  let mut members := #[]
  for m in children j do
    match kind m with
    | "TemplateArgument" => continue
    | "TypedefDecl" | "TypeAliasDecl" =>
      checkAttributes r.file.source m
      aliases := aliases.push m
    | "FriendDecl" => if !(children m).isEmpty then r.file.source.reject m "friend definition"
    | "FunctionTemplateDecl" =>
      checkAttributes r.file.source m
      for d in children m do
        if (kind d == "CXXConstructorDecl" && (body d).isSome && !(str d "mangledName").isEmpty) ||
            (kind d == "CXXMethodDecl" && !direct d && keys.contains (str d "mangledName")) then
          members := members.push d
    | "CXXMethodDecl" =>
      if !direct m && keys.contains (str m "mangledName") then members := members.push m
    | _ => members := members.push m
  let j := (j.setObjVal! "kind" (.str "CXXRecordDecl")).setObjVal! "name" (.str r.qualified)
  return {r with node := (j.setObjVal! "inner" (.arr members)).setObjVal! "concreteAliases" (.arr aliases)}

private def close (cat : Catalog) : Nat → Closure → Need × Chain → IO Closure
  | 0, _, (_, path) => fail "Dependency nesting limit" [("chain", toJson path)]
  | n+1, acc, (.function key, path) => do
    if acc.funcs.any (·.key == key) then return acc
    let group := cat.group key
    let [d] := group.filter (fun f => (body f.node).isSome)
      | fail s!"Expected one definition of {(group.head?.map Decl.signature).getD key} in this translation unit"
          (("chain", toJson path) :: choices group)
    let path := path ++ [note d.file d.node "declaration" d.qualified]
    if d.qualified.contains "(unresolved)" || d.qualified.contains "?" then
      fail "Unsupported unnamed or unresolved scope or template argument" [("chain", toJson path)]
    if flag d.node "immediate" then
      fail s!"A consteval function has no runtime invocation: {d.signature}" [("chain", toJson path)]
    if let some b := body d.node then checkBodyOrigin cat d path 1024 b
    let mut acc := {acc with funcs := acc.funcs.push d, paths := acc.paths.push (d,path)}
    let method := kind d.node == "CXXMethodDecl" && !direct d.node
    if method then
      unless cat.records.any (fun r => r.qualified == d.owner && r.file.absolute == d.file.absolute &&
          (children r.node).any (fun m => str m "id" == str d.node "id" ||
            (kind m == "FunctionTemplateDecl" && (children m).any (fun m => str m "id" == str d.node "id")))) do
        fail s!"Expected an inline member definition for {d.signature}" [("chain", toJson path)]
      acc ← close cat n acc (.layout d.owner, path)
    let refs ← references cat d.file path 1024 d.node
    acc ← refs.foldlM (close cat n) acc
    if method then return acc
    return {acc with directRows := acc.directRows ++ group.toArray}
  | n+1, acc, (.layout name, path) => do
    if acc.layouts.any (·.qualified == name) then return acc
    let [r] := cat.records.toList.filter (·.qualified == name)
      | fail s!"Ambiguous layout for {name}" [("chain", toJson path)]
    let path := path ++ [note r.file r.node "layout" name]
    if !(field r.node "bases").isNull || flag (field r.node "definitionData") "isPolymorphic" then
      fail s!"Unsupported dynamic dispatch or base layout in {name}" [("chain", toJson path)]
    let projected ← match projectLayout r [] with
      | .ok r => pure r
      | .error e => fail e [("chain", toJson path)]
    let refs ← references cat r.file path 1024 projected.node
    refs.foldlM (close cat n) {acc with layouts := acc.layouts.push r, paths := acc.paths.push (r,path)}

private def diagnostics (acc : Closure) (msg : String) : Fields :=
  let path := acc.paths.toList.reverse.findSome? fun (d, path) => do
    guard (msg.startsWith (d.file.source.path ++ ":"))
    let _ :: l :: c :: _ := msg.splitOn ":" | none
    let l ← l.toNat?
    let c ← c.toNat?
    let start := location d.file d.node
    let first := (start.lookup "line").bind (fun j => j.getNat?.toOption) |>.getD 0
    let last := num (field (field d.node "range") "end") "line"
    guard (first ≤ l && l ≤ max first last)
    if l == first then guard (num (position d.node) "col" ≤ c)
    return path
  [("chain", toJson (path.getD [])), ("paths", toJson (acc.paths.map Prod.snd))]

/-- An inline static member is projected as a direct function. Keep the
    concrete type declarations visible at its declaration even though its
    owner needs no object layout. A qualified name alone is insufficient
    to identify the specialization. -/
private def scopedStatic (cat : Catalog) (d : Decl) : Check Decl := do
  unless direct d.node && !(str d.node "id").isEmpty do return d
  let owners := cat.records.filter fun r =>
    r.qualified == d.owner && kind r.node == "ClassTemplateSpecializationDecl" &&
    (children r.node).any (fun m => str m "id" == str d.node "id")
  if owners.isEmpty then return d
  let #[r] := owners | d.file.source.reject d.node "ambiguous static method owner"
  let mut aliases := #[]
  for m in children r.node do
    if str m "id" == str d.node "id" then break
    if ["TypedefDecl","TypeAliasDecl"].contains (kind m) then
      checkAttributes r.file.source m
      aliases := aliases.push m
  return {d with node := d.node.setObjVal! "concreteAliases" (.arr aliases)}

private def render (cat : Catalog) (d : Decl) : IO (Json × Func) := do
  -- Darwin spells the entry point "_main" in mangledName. Keep that
  -- symbol intact and also recognize the global source declaration.
  if d.key == "main" || d.qualified == "main" then
    if let some g := cat.startup[0]? then
      fail s!"Unmodeled startup or teardown declaration {g.qualified} at {g.file.source.loc g.node}"
        [("chain", toJson [note d.file d.node "declaration" d.qualified,
          note g.file g.node "global" g.qualified])]
  let acc ← close cat 512 {} (.function d.key, [])
  let keys := acc.funcs.toList.map Decl.key
  let needed := cat.records.filter fun d => acc.layouts.any (·.qualified == d.qualified)
  let .ok layouts := needed.mapM (fun r => projectLayout r keys)
    | fail "Unsupported record projection"
  let prepare := fun (d : Decl) => do
    let d ← scopedStatic cat d
    pure {d with node := ← Enumerators.project cat.enumerators 1024 d.node}
  let directRows ← match acc.directRows.mapM prepare with
    | .ok rows => pure rows
    | .error message => fail message (diagnostics acc message)
  let rows := (directRows ++ layouts).toList
  for a in rows do
    if rows.any (fun b => b.file.absolute != a.file.absolute && b.file.source.path == a.file.source.path) then
      fail s!"Ambiguous source label {a.file.source.path}"
  let p ← match Header.project (rows.map fun r => (r.file,r.node)) d.key with
    | .ok p => pure p
    | .error message => fail message (diagnostics acc message)
  unless keys.all (fun k => p.funcs.any (·.name == k)) do fail "Missing required function"
  let source ← IO.ofExcept (Import.renderProject p)
  let excluded := cat.functions.filterMap fun f =>
    if keys.contains f.key || (body f.node).isNone then none else some f.signature
  let owners := cat.records.filterMap fun r => Id.run do
    if !acc.funcs.any (·.owner == r.qualified) then return none
    let aliases := (children r.node).filterMap fun a =>
      if ["TypedefDecl","TypeAliasDecl"].contains (kind a) then
        some <| Json.mkObj [("name", field a "name"), ("type", .str (qual a)),
          ("spelling", field (field a "type") "qualType")]
      else none
    return some <| Json.mkObj <| [("owner", .str r.qualified), ("aliases", toJson aliases),
      ("layoutRequired", toJson (needed.any (·.qualified == r.qualified)))] ++ location r.file r.node
  let points := acc.funcs.toList.zipIdx.flatMap fun (fn,i) =>
    occurrences cat.enumerators fn 1024 (toString i) ((body fn.node).getD fn.node)
  let some fn := p.funcs.find? (·.name == d.key) | fail "Missing selected function"
  let report := Json.mkObj <| d.fields ++ [
    ("source", .str source), ("occurrences", toJson points),
    ("included", toJson (acc.funcs.map (fun f => Json.mkObj f.fields))),
    ("owners", toJson owners), ("modeledSymbols", toJson (p.funcs.map Func.name)),
    ("paths", toJson (acc.paths.map Prod.snd)),
    ("layouts", toJson (layouts.map Decl.qualified)), ("excluded", toJson excluded)]
  return (report, fn)

private def clang (entry : Json) (args : Array String) : IO String := do
  let flags ← IO.ofExcept (Lean.fromJson? (field entry "flags") : Except String (Array String))
  let input := (field entry "input").getStr?.toOption.getD (str entry "file")
  let p ← IO.Process.output {
    cmd := "timeout", cwd := some (str entry "directory"),
    args := #["120", str entry "compiler"] ++ flags ++ args ++ #["--", input] }
  if p.exitCode == 124 then fail "Clang exceeded 120 seconds" [] "budget_exhausted"
  unless p.exitCode == 0 do
    fail (p.stderr ++ "\nPrepare generated inputs with cmake --build or reconfigure the selected tree.")
      [] "import_failure"
  return p.stdout

/-- Use -MM for declaration-root selection only. The build receipt always
includes **all** -M dependencies, including system and omitted definitions. -/
private def catalog (entry : Json) : IO Catalog := do
  let deps ← clang entry #["-MM","-MT","unit"]
  let paths ← IO.ofExcept (Terminal.Database.makeWords deps)
  let mut files : Files := []
  for path in paths do
    let absolute ← IO.FS.realPath (FilePath.mk (str entry "directory") / path)
    let label := absolute.fileName.getD path
    let file : Header.File := ⟨absolute.toString, ⟨label, ← IO.FS.readBinFile absolute⟩⟩
    files := (path,file) :: (absolute.toString,file) :: files
  let output ← clang entry #["-fsyntax-only","-Xclang","-ast-dump=json"]
  let roots ← match SystemHeaders.roots output (fun path => (origin? files path).isSome) with
    | .ok roots => pure roots
    | .error e => fail s!"Unsupported Clang JSON encoding: {e}"
  let mut cat : Catalog := {files}
  let mut last := ""
  for (origin, j) in roots do
    let some f := origin? files origin | continue
    -- An included namespace can end back in the source. Clang then elides
    -- the file on the *next* top-level declaration as well.
    let start := if last.isEmpty || !(str (position j) "file").isEmpty then origin else last
    let origins ← IO.ofExcept (locations 1024 {last := start} j)
    last := origins.last
    cat ← IO.ofExcept (visit files origins 128 f "" "" [] cat j)
  return cat

/-- Keep the selected definition available for structural analysis without
    serializing Clang's temporary identifiers into the translation receipt. -/
def selectFunction (entry : Json) (query : String) : IO (Json × Func) := do
  let cat ← catalog entry
  render cat (← choose cat.candidates query)

/-- Inspect concrete definitions from one Clang catalog. The callback can
    check parameter types before asking for the translated body. Resolve the
    reported signature just as a subsequent command would. -/
def mapDefinitions (entry : Json) (analyze : Json → IO Func → IO Json) : IO (Array Json) := do
  let cat ← catalog entry
  let candidates := cat.candidates
  let mut out := #[]
  for d in candidates do
    if (body d.node).isNone then continue
    let project : IO Func := do
      let selected ← choose candidates d.signature
      unless selected.key == d.key do fail s!"Cannot select {d.signature} unambiguously"
      return (← render cat selected).2
    out := out.push (← analyze (Json.mkObj d.fields) project)
  return out

def select (entry : Json) (query : Option String) : IO Json := do
  if let some q := query then return (← selectFunction entry q).1
  return Json.mkObj (choices (← catalog entry).candidates)

end Theseus.Frontend.Project
