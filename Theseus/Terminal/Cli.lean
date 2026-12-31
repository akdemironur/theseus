import Theseus.Terminal.Audit
import Theseus.Terminal.Session
import Theseus.Terminal.Playback
import Theseus.Terminal.Repair
import Theseus.Terminal.QueryDiff
import Theseus.Terminal.Counterexample
import Theseus.Terminal.TransformSearch
import Theseus.Terminal.ContractCatalog

namespace Theseus.Terminal
open Lean System

def commands := ["doctor","install","catalog","spec","diff-query","start","init","inspect","generate","check","goals","explain",
  "suggest","lock","verify","replay","trust","pack-query","counterexample","check-change","check-query","match-query",
  "replay-query","refute-transform","profile","task","session","cancel","audit","playback","help"] ++
  Repair.commands

def guide := "Theseus terminal (theseus.project/v1)
  theseus doctor | install NEW_DIRECTORY [--with-model-laws]
  theseus catalog [--json]   list named queries and transforms with their interview examples
  theseus catalog --project [--examples FILE [--try N]] [--compile-commands PATH]   rank proof candidates across all build entries
    With independent examples, try the first N matching proofs in temporary projects.
  theseus catalog --tu FILE [--compile-commands PATH] [--entry INDEX]   find eligible array loops
  theseus diff-query --before FILE --after FILE   compare two generated specs without running Lean
  theseus spec [--contract NAME | --infer-slice | --infer-keyed | --infer-subarray | --infer-excursion | --infer-window | --infer-window-first | --infer-distance | --infer-crossing] [--examples FILE]             narrow query contracts before import
    Use --infer-keyed for a threshold, seed, previous reading, prior record or width. Three examples distinguish 46 contracts.
    Use --infer-crossing for the first index where a running sum satisfies one of six comparisons.
    Use --infer-distance for total absolute deviation from a fixed target or total motion since a previous reading.
    Use --infer-window-first to find the start of the first full window whose sum passes a comparison with zero.
    Use --infer-window for the minimum or maximum full-window sum or its first or last start.
    Use --infer-excursion for a maximum rise, maximum drop or running balance extremum.
    Use --infer-slice for a read-only array with no key. Ask up to four questions or label six inputs at once.
    Use --infer-subarray for minimum or maximum sums over a contiguous interval, with or without empty intervals.
    Use --infer-extremum to choose a minimum or maximum value or its position.
    Use --infer-arg-extremum for the first or last index of the minimum or maximum.
    Use --infer-neighbors to choose a pair position, count, longest run or 0/1 order check.
    Use --infer-order for 0/1 checks of ordering, repeats or changes between neighbors.
    Use --infer-adjacent for the first matching pair or the first element that breaks sorted order.
    Use --infer-pair-run for the longest contiguous run of related neighbors.
    Use --infer-pair-count to count comparisons between neighbors within the slice.
    Use --infer-records to count new highs or lows, with or without ties.
    Use --infer-transition to count rises, falls, repeats, changes or non-strict steps from a seed.
    Use --infer-balance for a running minimum or maximum balance, seeded sum, product or extremum.
    Use --infer-fold to distinguish a seeded minimum, maximum, sum or product.
    Use --infer-where '[0,42]' to compare all filtered operations, including signed sums and indices.
    Use --infer-scan '[0,42]' to compare counts, first hits, last endpoints, trailing misses and longest runs.
    Use --infer-search '[0,42]' for a first match returning length (--find-where) or -1 (--index-where) on a miss.
    Use --infer-index '[0,42]' for a first (--index-where) or last (--last-index-where) index with a -1 fallback.
    Use --infer-flag '[0,42]' to distinguish any from all and infer its filter.
    Use --any-where or --all-where with a comparison filter for an integer 0/1 result.
    Use --infer-sum '[0,42]' to infer a filter for a signed sum from zero.
    Use --infer-count '[0,42]' to explore count filters with these literals and the key.
    Use --sum-where '[[\">=\",\"key\"]]' to sum matching inputs from zero with checked int32 prefixes.
    Use --count-where '[[\">=\",0],[\"<=\",\"key\"]]' with spec, start or generate for an explicit count.
    Use the same comparisons with --find-where (first index), --since-last-where (trailing misses)
    or --last-end-where (one past the last match). On a miss they return length, length and zero.
    Use --infer-run '[0,42]' for a matching prefix (--prefix-where), suffix (--suffix-where),
    longest contiguous run anywhere (--longest-run-where) or total (--count-where).
  theseus start --target NEW --function SIGNATURE [--contract NAME | --infer-slice | --infer-keyed | --infer-subarray | --infer-excursion | --infer-window | --infer-window-first | --infer-distance | --infer-crossing] [--examples FILE] [--preview]
    Add --preview --check to try the generated Lean proof without registering a target.
    Accepts --compile-commands, --tu and --entry as for init. Replay catalog selections with --expect-build DIGEST.
    Use --from-query FILE_OR_DIR --expect-lock DIGEST to reuse a reviewed query on a new implementation.
  theseus pack-query --target NAME --expect-lock DIGEST --out NEW_FILE
  theseus replay-query --from-query FILE_OR_DIR --expect-lock DIGEST --bundle DIR --expect-bundle-lock DIGEST
    Check archived model evidence without a checkout. A replayed refutation exits 1.
  theseus init [--target NAME] [--compile-commands PATH] [--tu FILE] [--entry INDEX]
  theseus inspect [--function SIGNATURE] [--target NAME]
  theseus spec --infer-transform [--examples FILE]   select a mutable contract by the before/after arrays
    Add --function SIGNATURE [--tu FILE] to narrow by C++ signature and inspect the argument roles.
    Supply xs, after and expected (null for void). Include key for any scalar argument.
    Use --infer-transform or --transform NAME with spec, start or generate and the same examples.
  theseus start --target NEW --function SIGNATURE --transform NAME [--preview]
  theseus generate --transform NAME            verify an allocated mutable slice
    Void operations include reverse, sort-012, delay, rotate-left, rectify, number-rows and reflect.
    Adjacent pairs support pair-min, pair-max, mark-rise, mark-fall, mark-change and mark-equal.
    Void calls with key include zero-prefix, zero-suffix, index-prefix, index-suffix, fill, zero-key,
    classify, clamp-min and clamp-max.
    Filters include remove-key, keep-key, keep-lt, keep-le, keep-gt and keep-ge.
    Use partition-lt, partition-le, partition-gt, partition-ge, partition-eq or partition-ne for splits.
    Use lock and verify for these in-place library contracts. Query replay and trust are unavailable.
  theseus generate [--apply]                   create or refresh Imported.lean
  theseus generate [--contract NAME | --infer-slice | --infer-keyed | --infer-subarray | --infer-excursion | --infer-window | --infer-window-first | --infer-distance | --infer-crossing] [--examples FILE]  write a query spec and proof for review
    count-equal, count-ne, count-lt, count-le, count-gt, count-ge, lower-bound, upper-bound
    seeded-min, seeded-max   return the minimum or maximum including the signed key as the seed
    seeded-sum               add to the signed seed when every intermediate total fits int32
    seeded-product           multiply the seed by each element when every partial product fits int32
  theseus check [--changed | --fresh]         feedback only
  theseus goals | explain ID | suggest ID | profile
  theseus lock [--update-source | --revision] freeze the reviewed claim
  theseus verify | replay                     fresh audit and kernel replay
  theseus trust [--expect-lock DIGEST]        require a semantic claim and independent replay
  theseus match-query --from-query FILE_OR_DIR --expect-lock DIGEST [--tu FILE] [--json]
  theseus check-query --function SIGNATURE --from-query FILE_OR_DIR --expect-lock DIGEST [--out NEW_DIRECTORY]
    Check a local implementation without registering a project target.
  theseus check-change --target NAME --expect-lock DIGEST [--proof FILE] [--out NEW_DIRECTORY]
    Both checks can compare up to eight proof files with --proofs JSON_ARRAY.
    Prove a reviewed query on the current code or search for a counterexample. Only a positive proof exits 0.
  theseus refute-transform --target NAME --expect-lock DIGEST [--out NEW_DIRECTORY]
    Check a transform for wrong returns and writes. Use --fuel 1..1024.
    Choose --from-examples for locked inputs or --from-boundaries for the contract's edge cases.
    Otherwise enumerate with --max-length and --values.
  theseus counterexample --target NAME --expect-lock DIGEST [--out NEW_DIRECTORY]
    Search a changed query before refreshing its import. Optional --max-length N --fuel N --values '[0,-1,1]'
    check-change and check-query try examples, comparison boundaries and short lists in order if the proof fails.
    Choose one with --from-examples, --from-boundaries, or explicit --max-length / --values.
  theseus repairability --editable NAME [--request FILE] [--out NEW_DIRECTORY]
  theseus grouping --request FILE [--out NEW_DIRECTORY]
  theseus localize | requirements [--editable NAME ...] [--request FILE] [--out NEW_DIRECTORY]
    Search limits: --arity 0..7 --depth N --nodes N. Default input: verification/TARGET/repair.json
  theseus verify | replay | trust --bundle DIRECTORY [--expect-lock DIGEST]
  theseus session | cancel                    JSON lines, or interrupt a worker
  theseus audit | playback [--native]          optional contract and witness checks
  theseus task graph | export | worker | check | compose | diff
Use --target NAME to override the active target. Use --json for protocol responses.
Read docs/Terminal.md for examples, the trust boundary and failure codes."

inductive Inference where
  | transform
  | sumFilter (literals : String)
  | filters (literals : String) (family : Query.FilterFamily)
  | fold | balance | extremum | argExtremum | records | transition | pairRun | pairCount | adjacent | order | neighbors
  | interview (kind : Query.NamedInterview)

structure Options where
  target : Option String := none
  file : Option String := none
  unit : Option String := none
  index : Option Nat := none
  query : Option String := none
  transform : Option Transform := none
  contract : Option Query.Operation := none
  examples : Option String := none
  inference : Option Inference := none
  fromQuery : Option FilePath := none
  packFile : Option FilePath := none
  preview : Bool := false
  checkPreview : Bool := false
  apply : Bool := false
  fresh : Bool := false
  detail : Bool := false
  native : Bool := false
  modelLaws : Bool := false
  timeout : Nat := 240
  lock : String := "lock"
  expectedLock : Option String := none
  expectedBuild : Option String := none
  project : Bool := false
  trials : Nat := 0
  bundleLock : Option String := none
  bundle : Option String := none
  repair : Repair.Options := {}
  search : Counterexample.Options := {}
  args : List String := []

private def validDigest (v : String) : Bool :=
  v.length == 64 && v.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

private def parse (op : String) (o : Options) : List String → IO Options
  | [] => pure o
  | "--target" :: v :: xs => parse op {o with target := v} xs
  | "--bundle" :: v :: xs => do
    unless ["verify","replay","trust","replay-query"].contains op && !v.isEmpty && !v.startsWith "--" do
      reject "invalid_input" "Use verify, replay, trust or replay-query --bundle DIRECTORY"
    parse op {o with bundle := some v} xs
  | "--from-query" :: v :: xs => do
    unless ["start","check-query","match-query","replay-query"].contains op && !v.isEmpty && !v.startsWith "--" do
      reject "invalid_input" "Use --from-query FILE_OR_DIR --expect-lock DIGEST"
    parse op {o with fromQuery := some v} xs
  | "--expect-build" :: v :: xs => do
    unless ["start","spec"].contains op && validDigest v do
      reject "invalid_input" "Use --expect-build with a lowercase SHA-256 digest from catalog"
    parse op {o with expectedBuild := some v} xs
  | "--expect-lock" :: v :: xs => do
    unless ["start","trust","verify","replay","pack-query","counterexample","check-change","check-query",
        "match-query","replay-query","refute-transform"].contains op && validDigest v do
      reject "invalid_input" "Expected --expect-lock followed by a lowercase SHA-256 digest"
    parse op {o with expectedLock := some v} xs
  | "--expect-bundle-lock" :: v :: xs => do
    unless op == "replay-query" && validDigest v do
      reject "invalid_input" "Use replay-query --expect-bundle-lock with a lowercase SHA-256 digest"
    parse op {o with bundleLock := some v} xs
  | "--detail" :: xs => parse op {o with detail := true} xs
  | "--timeout" :: v :: xs => do
    let some t := v.toNat? | reject "invalid_input" "Use --timeout SECONDS"
    unless 0 < t && t ≤ 240 do reject "invalid_input" "Use 1..240 seconds"
    parse op {o with timeout := t} xs
  | "--entry" :: v :: xs => do
    let some n := v.toNat? | reject "invalid_input" "Use a numeric --entry"
    unless ["init","start","spec","catalog","check-query","match-query"].contains op do reject "invalid_input" "Use init, start, spec --infer-transform --function, match-query or check-query --entry INDEX"
    parse op {o with index := n} xs
  | "--tu" :: v :: xs => if ["init","start","spec","catalog","check-query","match-query"].contains op then parse op {o with unit := v} xs else reject "invalid_input" guide
  | "--compile-commands" :: v :: xs =>
    if ["init","start","spec","catalog","check-query","match-query"].contains op then parse op {o with file := v} xs else reject "invalid_input" guide
  | "--function" :: v :: xs =>
    if ["inspect","start","spec","check-query"].contains op then parse op {o with query := v} xs else reject "invalid_input" guide
  | "--check" :: xs =>
    if op == "start" then parse op {o with checkPreview := true} xs else reject "invalid_input" guide
  | "--preview" :: xs =>
    if op == "start" then parse op {o with preview := true} xs else reject "invalid_input" guide
  | "--infer-transform" :: xs => do
    unless ["spec","start","generate"].contains op do reject "invalid_input" "Use spec, start or generate --infer-transform"
    parse op {o with inference := some .transform} xs
  | "--transform" :: v :: xs => do
    unless ["spec","start","generate"].contains op do reject "invalid_input" "Use spec, start or generate --transform NAME"
    parse op {o with transform := some (← Transform.parse v)} xs
  | "--contract" :: v :: xs => do
    unless ["spec","start","generate"].contains op do reject "invalid_input" "Use spec, start or generate --contract NAME"
    parse op {o with contract := some (← Query.parse v)} xs
  | "--infer-crossing" :: xs => do
    unless ["spec","start","generate"].contains op do reject "invalid_input" "Use spec, start or generate --infer-crossing"
    parse op {o with inference := some (.interview .crossing)} xs
  | "--infer-distance" :: xs => do
    unless ["spec","start","generate"].contains op do reject "invalid_input" "Use spec, start or generate --infer-distance"
    parse op {o with inference := some (.interview .distance)} xs
  | "--infer-window-first" :: xs => do
    unless ["spec","start","generate"].contains op do reject "invalid_input" "Use spec, start or generate --infer-window-first"
    parse op {o with inference := some (.interview .windowFirst)} xs
  | "--infer-window" :: xs => do
    unless ["spec","start","generate"].contains op do reject "invalid_input" "Use spec, start or generate --infer-window"
    parse op {o with inference := some (.interview .window)} xs
  | "--infer-excursion" :: xs => do
    unless ["spec","start","generate"].contains op do reject "invalid_input" "Use spec, start or generate --infer-excursion"
    parse op {o with inference := some (.interview .excursion)} xs
  | "--infer-subarray" :: xs => do
    unless ["spec","start","generate"].contains op do reject "invalid_input" "Use spec, start or generate --infer-subarray"
    parse op {o with inference := some (.interview .subarray)} xs
  | "--infer-slice" :: xs => do
    unless ["spec","start","generate"].contains op do reject "invalid_input" "Use spec, start or generate --infer-slice"
    parse op {o with inference := some (.interview .slice)} xs
  | "--infer-keyed" :: xs => do
    unless ["spec","start","generate"].contains op do reject "invalid_input" "Use spec, start or generate --infer-keyed"
    parse op {o with inference := some (.interview .keyed)} xs
  | "--infer-extremum" :: xs => do
    unless op == "spec" do reject "invalid_input" "Use spec --infer-extremum before choosing a result"
    parse op {o with inference := some .extremum} xs
  | "--infer-arg-extremum" :: xs => do
    unless op == "spec" do reject "invalid_input" "Use spec --infer-arg-extremum before choosing an index"
    parse op {o with inference := some .argExtremum} xs
  | "--infer-neighbors" :: xs => do
    unless op == "spec" do reject "invalid_input" "Use spec --infer-neighbors before choosing a return convention"
    parse op {o with inference := some .neighbors} xs
  | "--infer-order" :: xs => do
    unless op == "spec" do reject "invalid_input" "Use spec --infer-order before choosing an ordering predicate"
    parse op {o with inference := some .order} xs
  | "--infer-adjacent" :: xs => do
    unless op == "spec" do reject "invalid_input" "Use spec --infer-adjacent before choosing an endpoint"
    parse op {o with inference := some .adjacent} xs
  | "--infer-pair-run" :: xs => do
    unless op == "spec" do reject "invalid_input" "Use spec --infer-pair-run before choosing a comparison"
    parse op {o with inference := some .pairRun} xs
  | "--infer-pair-count" :: xs => do
    unless op == "spec" do reject "invalid_input" "Use spec --infer-pair-count before choosing a comparison"
    parse op {o with inference := some .pairCount} xs
  | "--infer-records" :: xs => do
    unless op == "spec" do reject "invalid_input" "Use spec --infer-records before choosing a record policy"
    parse op {o with inference := some .records} xs
  | "--infer-transition" :: xs => do
    unless op == "spec" do reject "invalid_input" "Use spec --infer-transition before choosing a comparison"
    parse op {o with inference := some .transition} xs
  | "--infer-balance" :: xs => do
    unless op == "spec" do reject "invalid_input" "Use spec --infer-balance before choosing an accumulator"
    parse op {o with inference := some .balance} xs
  | "--infer-fold" :: xs => do
    unless op == "spec" do reject "invalid_input" "Use spec --infer-fold before choosing a signed fold"
    parse op {o with inference := some .fold} xs
  | "--infer-sum" :: v :: xs => do
    unless op == "spec" do reject "invalid_input" "Use spec --infer-sum '[0]' before choosing --sum-where"
    parse op {o with inference := some (.sumFilter v)} xs
  | "--infer-count" :: v :: xs => do
    unless op == "spec" do reject "invalid_input" "Use spec --infer-count '[0]' before choosing --count-where"
    parse op {o with inference := some (.filters v .count)} xs
  | "--infer-scan" :: v :: xs => do
    unless op == "spec" do reject "invalid_input" "Use spec --infer-scan '[0]' before choosing a scan"
    parse op {o with inference := some (.filters v .scan)} xs
  | "--infer-where" :: v :: xs => do
    unless op == "spec" do reject "invalid_input" "Use spec --infer-where '[0]' before choosing a filtered operation"
    parse op {o with inference := some (.filters v .combined)} xs
  | "--infer-run" :: v :: xs => do
    unless op == "spec" do reject "invalid_input" "Use spec --infer-run '[0]' before choosing a run length"
    parse op {o with inference := some (.filters v .run)} xs
  | "--infer-index" :: v :: xs => do
    unless op == "spec" do reject "invalid_input" "Use spec --infer-index '[]' before choosing a first or last index"
    parse op {o with inference := some (.filters v .index)} xs
  | "--infer-search" :: v :: xs => do
    unless op == "spec" do reject "invalid_input" "Use spec --infer-search '[]' before choosing a first-match search"
    parse op {o with inference := some (.filters v .search)} xs
  | "--infer-flag" :: v :: xs => do
    unless op == "spec" do reject "invalid_input" "Use spec --infer-flag '[0]' before choosing a flag"
    parse op {o with inference := some (.filters v .flag)} xs
  | "--examples" :: v :: xs => do
    unless ["spec","start","generate"].contains op && !v.isEmpty && !v.startsWith "--" do
      reject "invalid_input" "Use spec, start or generate --examples FILE"
    parse op {o with examples := some v} xs
  | "--apply" :: xs => if op == "generate" then parse op {o with apply := true} xs else reject "invalid_input" guide
  | "--with-model-laws" :: xs =>
    if op == "install" && !o.modelLaws then parse op {o with modelLaws := true} xs
    else reject "invalid_input" "Use install NEW_DIRECTORY [--with-model-laws]"
  | "--native" :: xs => if op == "playback" then parse op {o with native := true} xs else reject "invalid_input" guide
  | "--fresh" :: xs => parse op {o with fresh := true} xs
  | "--changed" :: xs => parse op o xs
  | "--proof" :: file :: xs => do
    unless ["check-change","check-query"].contains op && !file.isEmpty && !file.startsWith "--" do
      reject "invalid_input" "Use check-change or check-query --proof FILE"
    parse op {o with search := {o.search with proof := some file}} xs
  | "--from-examples" :: xs => do
    unless ["counterexample","check-change","check-query","refute-transform"].contains op do reject "invalid_input" guide
    parse op {o with search := {o.search with inputs := .examples}} xs
  | "--from-boundaries" :: xs => do
    unless ["counterexample","check-change","check-query","refute-transform"].contains op do reject "invalid_input" guide
    parse op {o with search := {o.search with inputs := .boundaries}} xs
  | a :: xs =>
    let scan := Query.scans.find? (·.flag == a)
    if scan.isSome || a == "--sum-where" || a == "--index-where" || a == "--last-index-where" then do
      unless ["spec","start","generate"].contains op do
        reject "invalid_input" s!"Use {a} with spec, start or generate"
      let v :: rest := xs | reject "invalid_input" s!"Missing comparisons for {a}"
      match Query.CountWhere.parse v with
      | .error why => reject "invalid_input" why
      | .ok clauses =>
        let contract := match scan with
          | some s => Query.Operation.filtered s clauses
          | none => match a with
            | "--index-where" => .indexWhere clauses
            | "--last-index-where" => .lastIndexWhere clauses
            | _ => .sumWhere clauses
        parse op {o with contract := some contract} rest
    else if op == "pack-query" && a == "--out" then do
      let value :: rest := xs | reject "invalid_input" "Use --out NEW_FILE"
      if value.isEmpty || value.startsWith "--" then reject "invalid_input" "Use --out NEW_FILE"
      parse op {o with packFile := some value} rest
    else if ["counterexample","check-change","check-query"].contains op ||
        (op == "refute-transform" && ["--out","--values","--max-length","--fuel"].contains a) then do
      if a == "--proofs" && op == "counterexample" then reject "invalid_input" "Use check-change or check-query --proofs"
      let value :: rest := xs | reject "invalid_input" s!"Missing value for {a}"
      parse op {o with search := ← o.search.set a value} rest
    else if Repair.commands.contains op then do
      let value :: rest := xs | reject "invalid_input" s!"Missing value for {a}"
      parse op {o with repair := ← o.repair.set a value} rest
    else if op == "lock" && ["--revision","--update-source"].contains a && o.lock == "lock" then
      parse op {o with lock := a} xs
    else if op == "task" || ["install","explain","suggest"].contains op && !a.startsWith "--" then
      parse op {o with args := o.args ++ [a]} xs
    else reject "invalid_input" s!"Unexpected argument {a}. Run theseus help."

private def options (op : String) (args : List String) : IO Options := do
  if op == "catalog" && !args.isEmpty then
    let usage := "Use catalog [--project [--examples FILE [--try N]] | --tu FILE [--entry INDEX]] [--compile-commands PATH] [--json]"
    if args.contains "--project" then
      let mut opts : Options := {project := true}
      let mut pending := ""
      for arg in args do
        if !pending.isEmpty then
          if arg.isEmpty || arg.startsWith "--" then reject "invalid_input" usage
          if pending == "--try" then
            let some n := arg.toNat? | reject "invalid_input" "Use a positive --try count"
            if n == 0 then reject "invalid_input" "Use a positive --try count"
            opts := {opts with trials := n}
          else
            opts := if pending == "--examples" then {opts with examples := arg} else {opts with file := arg}
          pending := ""
        else
          unless ["--project","--compile-commands","--examples","--try"].contains arg && args.count arg == 1 do
            reject "invalid_input" usage
          if arg != "--project" then pending := arg
      unless pending.isEmpty do reject "invalid_input" usage
      return opts
    unless args.contains "--tu" && args.length % 2 == 0 do reject "invalid_input" usage
    for (arg,i) in args.zipIdx do
      let valid := if i % 2 == 0 then ["--tu","--compile-commands","--entry"].contains arg
        else !arg.isEmpty && !arg.startsWith "--"
      unless valid do reject "invalid_input" usage
  if op == "diff-query" then
    let usage := "Use diff-query --before FILE --after FILE"
    let (a,b) ← match args with
      | ["--before",a,"--after",b] | ["--after",b,"--before",a] => pure (a,b)
      | _ => reject "invalid_input" usage
    if [a,b].any (fun path => path.isEmpty || path.startsWith "--") then reject "invalid_input" usage
    return {args := [a,b]}
  for flag in ["--target","--function","--entry","--tu","--compile-commands","--timeout","--expect-lock","--expect-build",
      "--bundle","--request","--out","--depth","--arity","--nodes","--contract","--preview","--check","--examples",
      "--max-length","--values","--fuel","--from-examples","--from-boundaries",
      "--proof","--proofs","--from-query","--infer-count","--expect-bundle-lock"] do
    if args.count flag > 1 then reject "invalid_input" s!"Specify {flag} only once"
  if args.contains "--proof" && args.contains "--proofs" then reject "invalid_input" "Choose --proof or --proofs"
  let lists := ["--from-examples","--from-boundaries"].filter args.contains
  if lists.length > 1 || (!lists.isEmpty && (args.contains "--max-length" || args.contains "--values")) then
    reject "invalid_input" "Choose --from-examples, --from-boundaries or bounded input enumeration"
  if args.contains "--changed" && args.contains "--fresh" then
    reject "invalid_input" "Choose --changed or --fresh"
  let selectors := ["--infer-where", "--infer-count", "--infer-scan", "--infer-flag", "--infer-search", "--infer-run",
    "--infer-index", "--index-where", "--last-index-where", "--infer-balance", "--infer-fold", "--infer-sum", "--infer-slice", "--infer-keyed", "--infer-excursion", "--infer-window", "--infer-window-first", "--infer-distance", "--infer-crossing", "--infer-subarray", "--infer-extremum", "--infer-arg-extremum",
    "--infer-records", "--infer-transition", "--infer-pair-count", "--infer-pair-run", "--infer-adjacent", "--infer-order", "--infer-neighbors", "--sum-where", "--contract", "--transform", "--infer-transform"]
  let contracts := args.filter fun a => selectors.contains a || Query.scans.any (·.flag == a)
  if contracts.length > 1 then reject "invalid_input" "Choose a single contract or inference mode"
  if (args.contains "--transform" || args.contains "--infer-transform") && args.contains "--from-query" then
    reject "invalid_input" "In-place contracts do not accept query archives"
  if (!contracts.isEmpty || args.contains "--examples") &&
      args.contains "--apply" then
    reject "invalid_input" "Use generate --apply separately to accept changes to Imported.lean"
  if args.contains "--target" && ["doctor","install","spec"].contains op then
    reject "invalid_input" "Select a target with inspect --function SIGNATURE --target NAME"
  let auto := !args.contains "--values" && (op == "refute-transform" ||
    (["check-change","check-query"].contains op && !args.contains "--max-length"))
  let initial : Options := if auto then {search := {inputs := .automatic}} else {}
  let o ← parse op initial args
  if o.checkPreview && !o.preview then reject "invalid_input" "Use start --preview --check"
  if op == "spec" && (o.expectedBuild.isSome || o.index.isSome || o.unit.isSome || o.file.isSome || o.query.isSome) then
    let mutableSpec := if let some .transform := o.inference then true else o.transform.isSome
    unless mutableSpec && o.query.isSome do
      reject "invalid_input" "Project options require spec --function SIGNATURE with --infer-transform or --transform NAME."
  return o

private def Options.intent (o : Options) : IO Selection := do
  if o.transform.isSome then return ← Transform.resolve o.transform o.examples
  if let some .transform := o.inference then return ← Transform.resolve none o.examples
  let intent ← match o.inference with
    | some (.interview kind) => kind.resolve o.examples
    | _ => Query.resolve o.contract o.examples
  return (intent.map Selection.query).getD .draft

def dispatch (op : String) (o : Options) : IO Json := do
  unless commands.contains op do reject "invalid_input" s!"Unknown command {op}. Run theseus help."
  if op == "catalog" then
    if o.project then return ← ContractCatalog.forProject o.file o.examples o.trials
    if let some unit := o.unit then return ← ContractCatalog.forUnit o.file unit o.index
    return ContractCatalog.catalog.get
  if op == "diff-query" then
    let [a,b] := o.args | reject "invalid_input" "Expected two generated specs"
    return ← Query.diffQuery a b
  if op == "spec" then
    if let some query := o.query then
      return ← Project.suggestTransform query o.file o.unit o.index o.transform o.examples o.expectedBuild
    if o.transform.isSome then return ← Transform.suggest o.transform o.examples
    match o.inference with
    | some .transform => return ← Transform.suggest none o.examples
    | some (.filters values family) => return ← Query.inferFilters values o.examples family
    | some (.interview kind) => return ← kind.infer o.examples
    | some .extremum => return ← Query.inferExtremum o.examples
    | some .argExtremum => return ← Query.inferArgExtremum o.examples
    | some .neighbors => return ← Query.inferNeighbors o.examples
    | some .order => return ← Query.inferOrder o.examples
    | some .adjacent => return ← Query.inferAdjacent o.examples
    | some .pairCount => return ← Query.inferPairCount o.examples
    | some .pairRun => return ← Query.inferPairRun o.examples
    | some .records => return ← Query.inferRecords o.examples
    | some .transition => return ← Query.inferTransition o.examples
    | some .balance => return ← Query.inferBalance o.examples
    | some .fold => return ← Query.inferFold o.examples
    | some (.sumFilter values) => return ← Query.inferSum values o.examples
    | none => return ← Query.suggest o.examples o.contract
  let rt ← runtime
  if op == "doctor" then
    return (← rt.doctor).mergeObj (obj [("commands",toJson commands),("session",toJson
      ["state","goals","inspect","why","explain","suggest","branches","ask","step","try","fork","abandon",
       "diff","commit","reload","replay","profile","close"])])
  if op == "install" then
    let [dir] := o.args | reject "invalid_input" "Use install NEW_DIRECTORY [--with-model-laws]"
    return ← install rt dir o.modelLaws
  if op == "replay-query" then
    if o.target.isSome then reject "invalid_input" "Archived replay does not select a local target"
    let some path := o.fromQuery | reject "invalid_input" "Supply --from-query FILE_OR_DIR"
    let some digest := o.expectedLock | reject "invalid_input" "Supply the reviewed --expect-lock DIGEST"
    let some dir := o.bundle | reject "invalid_input" "Supply --bundle DIR"
    let some approved := o.bundleLock | reject "invalid_input" "Supply --expect-bundle-lock DIGEST"
    return ← Query.replayQuery rt path digest dir approved o.timeout
  if op == "match-query" then
    if o.target.isSome then reject "invalid_input" "Use --tu to select a local translation unit"
    let some archive := o.fromQuery | reject "invalid_input" "Supply --from-query FILE_OR_DIR"
    let some digest := o.expectedLock | reject "invalid_input" "Supply the reviewed --expect-lock DIGEST"
    return ← Project.matchQuery rt archive digest o.file o.unit o.index o.timeout
  if op == "check-query" then
    if o.target.isSome then reject "invalid_input" "Use --function to select a local definition without a target"
    let some query := o.query | reject "invalid_input" "Supply --function SIGNATURE"
    if query.trimAscii.isEmpty || query.startsWith "--" then reject "invalid_input" "Supply --function SIGNATURE"
    let some archive := o.fromQuery | reject "invalid_input" "Supply --from-query FILE_OR_DIR"
    let some digest := o.expectedLock | reject "invalid_input" "Supply the reviewed --expect-lock DIGEST"
    return ← Counterexample.checkQuery rt archive digest query o.file o.unit o.index o.search o.timeout
  if op == "start" then
    let some target := o.target | reject "invalid_input" "Use start --target NEW --function SIGNATURE"
    let some query := o.query | reject "invalid_input" "Supply --function SIGNATURE"
    if query.trimAscii.isEmpty || query.startsWith "--" then reject "invalid_input" "Supply --function SIGNATURE"
    let archive ← match o.fromQuery, o.expectedLock with
      | none, none => pure none
      | some folder, some digest => do
        if o.contract.isSome || o.examples.isSome || o.inference.isSome then
          reject "invalid_input" "A reviewed query already includes the contract and examples"
        pure (some (← Query.review rt folder digest o.timeout))
      | _, _ => reject "invalid_input" "Use --from-query FILE_OR_DIR and --expect-lock DIGEST together"
    let check := if o.checkPreview then some (fun (p : Project) => p.check "check" true o.timeout) else none
    return ← Project.start rt target query o.file o.unit o.index (← o.intent) o.preview archive o.expectedBuild check
  if op == "init" then return ← init o.file o.unit o.index o.target
  if op == "task" && o.args.head? == some "worker" then
    return ← Tasks.dispatch rt o.args (← IO.currentDir) ""
  let p ← load rt o.target
  if op == "pack-query" then
    let some digest := o.expectedLock | reject "invalid_input" "Supply the reviewed --expect-lock DIGEST"
    let some dst := o.packFile | reject "invalid_input" "Use --out NEW_FILE"
    return ← (← p.reviewedQuery digest o.timeout).pack dst
  if op == "refute-transform" then
    let some digest := o.expectedLock | reject "invalid_input" "Supply the reviewed --expect-lock DIGEST"
    return ← Transform.refute p digest o.search o.timeout
  if ["counterexample","check-change"].contains op then
    let some digest := o.expectedLock | reject "invalid_input" "Supply the reviewed --expect-lock DIGEST"
    let mode := if op == "check-change" then Counterexample.Mode.checkChange else .find
    return ← Counterexample.run p digest mode o.search o.timeout
  if op == "inspect" then return ← p.inspect o.query
  if op == "generate" then return ← p.generate o.apply (← o.intent)
  if op == "cancel" then return ← Session.cancel p
  let p ← match o.bundle with
    | none => p.refresh
    | some dir => do
      unless ← (FilePath.mk dir).isDir do reject "missing_input" s!"Missing verification bundle {dir}"
      let dir ← IO.FS.realPath dir
      let p ← ({p with dir} : Project).refresh
      Repair.checkPreview dir
      pure p
  if Repair.commands.contains op then return ← Repair.run p op o.repair o.timeout
  if op == "task" then
    let answer ← Tasks.dispatch rt o.args p.dir p.revision
    discard p.refresh
    return answer
  if op == "session" then
    Session.run p o.timeout o.fresh
    return status "finished"
  if op == "playback" then return ← Playback.run p o.timeout o.native
  if op == "audit" then return ← Audit.run p o.timeout
  let result ← p.check (if op == "lock" then o.lock else op) o.fresh o.timeout
    (expectedLock := o.expectedLock)
  if o.bundle.isSome then Repair.checkPreview p.dir
  if ["explain","suggest"].contains op then
    let [id] := o.args | reject "invalid_input" s!"Expected {op} ID"
    let g ← goalById result id
    if op == "suggest" then return suggest g (rows result "proposals")
    return status "context" [("goal",g),("snapshot",field result "snapshot")]
  return result

def exitCode (code : String) : UInt32 :=
  if ["ready","installed","initialized","selected","candidates","preview","generated","locked","packed","query_unchanged",
      "verified","counterexample","checked","context","suggestions","graph","exported","compared","conditional",
      "composed","played","cancelling","audited","unknown","analyzed","impossible","verified_repair","minimum_information","grouping_limit"].contains code
    then 0 else if ["open","inconclusive"].contains code then 2 else 1

def envelope (answer : Json) := answer.setObjVal! "schema" (js schema)

private def pairText (p : Json) : String :=
  s!"{str p "role"}  reading {num p "start"} ({field p "earlier"}) → " ++
  s!"reading {num p "endInclusive"} ({field p "later"})  difference {field p "difference"}"

private def intervalText (v : Json) : String :=
  s!"{str v "role"}  xs[{num v "start"}:{num v "endExclusive"}]  " ++
  s!"{(field v "values").compress}  sum {field v "sum"}"

private def printAnswer (op : String) (r : Json) : IO Unit := do
  let code := str r "status"
  IO.println <| String.intercalate "  " <|
    ([code, str r "signature", str r "theorem",str r "message"]).filter (!·.isEmpty)
  if !(str r "file").isEmpty then IO.println s!"{str r "file"}:{num r "line"}"
  if op == "catalog" then return ← ContractCatalog.display r
  if Repair.commands.contains op then Repair.display r
  if code == "query_changed" then
    IO.println s!"  {(str (field r "before") "name")} → {(str (field r "after") "name")}  domain {str r "domain"}"
    for k in ["domain","objective","roles","slots","examples"] do
      if (rows r "changes").contains (js k) then
        IO.println s!"  {k}  {(field (field r "before") k).compress} → {(field (field r "after") k).compress}"
    for k in ["domainWitness","reverseDomainWitness","returnWitness"] do
      unless (field r k).isNull do IO.println s!"  {k}  {(field r k).compress}"
    if (rows r "changes").contains (js "objective") && (field r "returnWitness").isNull then
      if str r "returnComparison" == "same_on_shared_int32" then
        IO.println "  The predictors agree on shared inputs with signed 32-bit elements and keys."
      else IO.println "  No differing return on the probes. Equivalence remains unproved."
    unless (rows r "exampleConflicts").isEmpty do
      IO.println s!"  Conflicting original examples  {(field r "exampleConflicts").compress}"
  if ["counterexample","check-change","check-query","refute-transform"].contains op then
    for trial in rows r "proofAttempts" do
      let tag := if field trial "index" == field r "selectedProof" then " (selected)" else ""
      IO.println s!"  {str trial "file"}  {str trial "status"}  {num trial "elapsedMs"} ms{tag}"
    let origin := field r "origin"
    unless origin.isNull do
      let before := if (field origin "xs").isNull then "" else s!"{(field origin "xs").compress} → "
      let label := if (field origin "boundary").isNull then s!"Reviewed example {num origin "sample"}"
        else s!"Boundary input {num origin "boundary"}"
      IO.println s!"{label}  {before}{(field (field r "witness") "xs").compress}"
    for change in rows r "operatorChanges" do
      IO.println s!"{str change "file"}:{num change "line"}  {str change "before"} → {str change "after"}"
    if code == "counterexample" then
      let replay := if op == "refute-transform" then "Library" else "Empty-kernel"
      IO.println s!"{replay} replay passed. Refutation lock {str r "refutationLock"}"
    if code == "refuted" then IO.println "Empty-kernel replay confirmed the counterexample."
  let boundary := field r "boundary"
  if !boundary.isNull then
    IO.println s!"Contract {str boundary "profile"}  lock {str r "lock"}"
    if op == "trust" || op == "replay-query" then
      IO.println s!"Model {str boundary "model"}  ({(rows boundary "modules").size} modules)"
      IO.println s!"Outside model {field boundary "outside"}  missing {field boundary "missing"}"
      if !(field r "trust").isNull then
        let proof := field (field r "trust") "proof"
        IO.println s!"Translation {str r "translation"}"
        IO.println s!"Axioms {field proof "axioms"}"
        IO.println s!"Empty-kernel replay passed for {num proof "declarations"} declarations"
  if code == "preview" then
    IO.println (str r "spec")
    IO.println (str r "proof")
    if str (field r "check") "status" == "checked" then
      IO.println "Lean checked the preview. No target was registered."
  if op == "spec" && !(str r "objective").isEmpty then IO.println (str r "objective")
  let keyRole := if op == "spec" then str r "keyRole" else str (field r "contract") "keyRole"
  match keyRole with
  | "record" => IO.println "Use the key as the record before this batch."
  | "previous" => IO.println "Use the key as the reading immediately before this batch."
  | "seed" => IO.println "Use the key as the initial accumulator."
  | "comparison" => IO.println "Use the key as a fixed comparison value."
  | "limit" => IO.println "Use the key as the signed limit."
  | "value" => IO.println "Use the key as the fill value."
  | _ => pure ()
  if op == "spec" && !(field r "filters").isNull then
    let name := if str r "family" == "sum-where" then "sum" else "count"
    IO.println s!"{(rows r "filters").size} of {num r "considered"} {name} filters remain."
    if !(str r "sumWhere").isEmpty then IO.println s!"--sum-where '{str r "sumWhere"}'"
    if !(str r "countWhere").isEmpty then IO.println s!"--count-where '{str r "countWhere"}'"
  if op == "spec" && !(field r "scans").isNull then
    IO.println s!"{(rows r "scans").size} of {num r "considered"} scans remain."
    if let #[chosen] := rows r "scans" then
      IO.println s!"--{str chosen "name"} '{str chosen "filter"}'"
  if op == "spec" && !(field r "int32Aliases").isNull then
    let proposed := field r "int32Aliases"
    IO.println s!"Review --{str proposed "name"} '{str proposed "filter"}'"
  let pair := field r "orderedPair"
  unless pair.isNull do IO.println (pairText pair)
  for p in rows (if op == "spec" then r else field r "contract") "orderedPairs" do
    IO.println s!"Example {num p "sample"}  {pairText p}  {str p "lemma"}"
  let interval := field r "sumInterval"
  unless interval.isNull do IO.println (intervalText interval)
  for v in rows (if op == "spec" then r else field r "contract") "sumIntervals" do
    IO.println s!"Example {num v "sample"}  {intervalText v}  {str v "lemma"}"
  for excluded in rows r "exclusions" do
    let fault := field excluded "overflow"
    IO.println <| s!"Example {num excluded "sample"} excluded at xs[{num fault "index"}]. " ++
      s!"{field fault "accumulator"} {str fault "operator"} {field fault "operand"} = {str fault "exactResult"} is outside int32."
  let mutableExamples := str r "family" == "transform"
  if mutableExamples then
    let source := field r "source"
    unless source.isNull do
      IO.println s!"{str source "signature"}  roles {(field source "roles").compress}  {num source "slots"} private slots"
    for row in rows r "suggestedExamples" do IO.println row.compress
    if field r "unchangedAllowed" == toJson true then
      IO.println "The original buffer would also satisfy every example with the stated return."
      IO.println s!"Review a case that requires a change  {(field r "effectExample").compress}"
    for prediction in rows r "predictions" do
      let cell := if (field prediction "index").isNull then "" else
        s!" at cell {num prediction "index"}, expected {field prediction "expected"}, got {field prediction "observed"}"
      IO.println s!"  {str prediction "name"}  {str prediction "reason"}{cell}"
    for a in rows (field r "question") "answers" do
      IO.println s!"  {(field a "example").compress}  {(field a "contracts").compress}"
  if !mutableExamples && op == "spec" && str r "decision" == "explicit" then
    for (row,i) in (rows r "suggestedExamples").toList.zipIdx do
      let key := if (field row "key").isNull then "" else s!"  key {field row "key"}"
      IO.println s!"  [{i}] {(field row "xs").compress}{key}  expected {field row "expected"}"
    let coverage := field r "coverage"
    if !coverage.isNull && (field coverage "accepted").isNull then
      IO.println "  No passing element found in these probes."
    for c in rows coverage "clauses" do
      IO.println s!"  Clause {num c "index"}  fails alone {field c "isolatedFailure"}  at equality {field c "boundary"}"
  let question := field r "question"
  if !mutableExamples && !question.isNull then
    let key := if (field question "key").isNull then "" else s!" with key {field question "key"}"
    IO.println s!"For {(field question "xs").compress}{key}, which answer fits?"
    for answer in rows question "answers" do
      let outcome := field answer "expected"
      let label := if outcome.isNull then "outside domain" else outcome.compress
      if (field answer "remaining").isNull then
        IO.println s!"  {label}  {(field answer "contracts").compress}"
      else IO.println s!"  {label}  {num answer "remaining"} remaining"
  if !(field r "batchInputs").isNull then
    let inputs := if (rows r "batchInputs").size == 2 then "both inputs" else "all six inputs"
    IO.println s!"Or label {inputs} at once  {(field r "batchInputs").compress}"
  if code == "inconsistent" then IO.println (field r "predictions").compress
  if ["inspect","init","start"].contains op then
    let e := field r "entry"
    if !e.isNull then IO.println s!"{str e "database"} [{num e "index"}] {str e "file"} {field e "flags"}"
  for key in ["diff","directory","next","log"] do
    unless (str r key).isEmpty do IO.println (str r key)
  for key in ["candidates","choices","diagnostics","chain","typeMatches","untried"] do
    for item in rows r key do
      let text := str item "data"
      if !text.isEmpty then IO.println (text.take 1000).toString
      else if op == "match-query" && code == "candidates" then
        IO.println s!"  {str item "reason"}  {str item "signature"}  {str item "message"}"
      else if !(str item "signature").isEmpty then IO.println (str item "signature")
      else IO.println item.compress
  for item in rows r "proposals" do
    if str item "kind" == "query_bound" then
      IO.println s!"Queries from {str item "fields"}  {str item "status"}  {str item "theorem"}"
      if str item "status" == "lower_bound" then
        IO.println s!"  At least {num item "minimumReads"} reads at {(field item "head").compress}"
        IO.println s!"  Read one field in each set  {(field item "mustHit").compress}"
        IO.println s!"  One cover of these alternatives  {(field item "exampleCover").compress}"
    if str item "kind" == "invariant_search" then
      IO.println s!"Search for {str item "candidate"}  {str item "grammar"}  {str item "status"}  {num item "explored"} combinations"
      if !(str item "theorem").isEmpty then
        IO.println s!"  No conjunction works in this language  {str item "theorem"}"
        for lesson in rows item "lessons" do
          IO.println s!"  Row {num lesson "row"}  {str lesson "phase"}  eliminated {(field lesson "eliminated").compress}"
      if str item "status" == "candidate" then
        let tests := (rows item "conjuncts").toList.map fun t => t.getStr?.toOption.getD "?"
        IO.println ("  " ++ String.intercalate " ∧ " (str item "requires" :: tests))
        let law := field item "rewrite"
        IO.println s!"  {str law "name"}  {str law "type"}"
        unless (str item "lowerBound").isEmpty do
          IO.println s!"  Shorter conjunctions ruled out by {str item "lowerBound"}"
        IO.println s!"  Still need Valid {str item "problem"} {str item "candidate"}"
    if str item "kind" == "view" then
      IO.println s!"View {str item "candidate"}  {str item "status"}  {num item "samples"} samples"
      let splits := rows item "separateOneOf"
      if splits.size > 1 then IO.println "  Distinguish at least one of these pairs"
      for pair in splits do
        IO.println s!"  Same observations {(field pair "equalOn").compress}"
        if splits.size == 1 then
          IO.println s!"    Must accept {(field pair "left").compress}"
          IO.println s!"    Must reject {(field pair "right").compress}"
        else IO.println s!"    {(field pair "left").compress} or {(field pair "right").compress}"
      if !(str item "theorem").isEmpty then
        IO.println s!"  Bad exit in the loop model {(field item "exit").compress}  {str item "theorem"}"
    if str item "kind" == "invariant" then
      IO.println s!"Invariant {str item "candidate"}  {str item "status"}  {num item "samples"} samples"
      if str item "status" == "refuted" then
        IO.println s!"  {str item "phase"}  {(field item "input").compress}  {(field item "constraint").compress}"
        IO.println s!"  {str item "theorem"}"
  for g in rows r "goals" do
    IO.println s!"{str g "id"}  {str g "state"}  {str g "first"}  ⊢ {(str g "target").take 200}"
    unless (rows g "refutations").isEmpty do
      IO.println s!"  Matching refutations {(field g "refutations").compress}"
  if op == "inspect" && code == "selected" then
    IO.println s!"result {field r "result"}  receiver {field r "receiver"}  key {field r "key"}"
  if code == "open" then
    if op == "start" then
      IO.println "The preview left open obligations. Register the draft to continue with goals or session."
    else IO.println "Inspect with theseus explain ID or use theseus session"
  if op == "profile" then
    for row in rows r "profile" do
      IO.println s!"{str row "module"}  {str row "action"}  {str row "reason"}  {num row "elapsed_ms"} ms  {field row "dependencies"}"
    for row in rows r "steps" do IO.println row.compress
  if ["doctor","task","explain","playback","audit"].contains op then IO.println r.pretty

def cli (args : List String) : IO UInt32 := do
  let json := args.contains "--json"
  let op :: rest := args.filter (· != "--json") | do
    IO.println (envelope (status "invalid_input" [("message",js guide)])).compress
    return 1
  if op == "help" || rest.contains "--help" then IO.println guide; return 0
  let r ← try dispatch op (← options op rest) catch e => pure (diagnostic e)
  if str r "status" == "finished" then return 0
  let r := envelope r
  if json || op == "session" || args.contains "--detail" then IO.println r.compress else printAnswer op r
  return exitCode (str r "status")

end Theseus.Terminal
