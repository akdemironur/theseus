import Theseus.Comparison
import Theseus.OrderExamples
import Theseus.Examples

/-! Exercises the rules which are deliberately absent from the fixed CLI trace. -/
open Theseus

private def intInfo : Info := ⟨.int, .prvalue, "choice.cpp:1:1"⟩
private def refInfo : Info := {intInfo with cat := .lvalue}
private def load (x : String) := Expr.cast intInfo "LValueToRValue" (.var refInfo x)
private def post := Expr.unary intInfo "++" true (.var refInfo "i")
private def pairFn : Func :=
  ⟨"pair", [⟨"a", .int, false⟩, ⟨"b", .int, false⟩], .int,
    .ret (some (.binary intInfo "+"
      (.binary intInfo "*" (load "a") (.lit intInfo 10)) (load "b"))), false⟩
private def program : Program := {funcs := [pairFn]}
private def mem : Memory := (({} : Memory).bind "i" false (.num 0)).toOption.getD {}
private def before : State := .live [.eval (.call intInfo "pair" [post, post])] [] mem
private def backwards : State :=
  .live (callCode intInfo "pair" [(post, 1), (post, 0)]) [] mem

private theorem reverseCall : Step program .all before backwards := by
  apply Step.callOrder (xs := [(post, 1), (post, 0)]) rfl
  exact ⟨List.Perm.swap _ _ [], by intro h; contradiction⟩

-- From the same state, f(i++, i++) admits both results. Only the
-- first step of the second derivation needs a different schedule.
example : ∃ t, Reaches program .all before t ∧ Final t (.normal 1) :=
  run_sound (fuel := 100) (by decide +kernel)

example : ∃ t, Reaches program .all before t ∧ Final t (.normal 10) := by
  have h : run program 100 backwards = some (.normal 10) := by decide +kernel
  obtain ⟨t, hr, hf⟩ := run_sound (mode := .all) h
  exact ⟨t, .cons reverseCall hr, hf⟩

example (a b : Expr) :
    Step program .all (.live [.eval (.binary intInfo "+" a b)] [] {})
      (.live [.eval b, .eval a, .binary intInfo "+" true] [] {}) :=
  .rightFirst rfl (by decide)

private def recordInfo : Info := {intInfo with ty := .record "C"}

example (a b : Expr) :
    Step program .all (.live [.eval (.construct recordInfo "c" [a, b])] [] {})
      (.live (ctorCode recordInfo "c" [(b, 1), (a, 0)]) [] {}) :=
  Step.ctorOrder (f := "c") (xs := [(b, 1), (a, 0)]) rfl (by decide) (List.Perm.swap _ _ [])

private def pairMem : Memory :=
  (mem.bind "j" false (.num 0)).toOption.getD {}
private def cmp : Info := {intInfo with ty := .bool}
private def eqState : State :=
  .live [.binary cmp "==" false] [.ptr ⟨2, 0⟩, .ptr ⟨1, 1⟩] pairMem

example : Step program .all eqState (.live [] [.num 1] pairMem) := by
  apply Step.onePastEq rfl (Or.inl rfl)
  exact Memory.unspecifiedEq_iff.mp (by decide)

example : ∃ t, Reaches program .fixed eqState t ∧ Final t (.normal 0) :=
  run_sound (fuel := 3) (by decide +kernel)

-- A malformed hand-built array AST can omit its required filler. Clang
-- supplies a filler or rejects the source, so this is a core-only guard.
example (i : Info) (arr : Value) (vs : Stack) (m : Memory) (k : Code) :
    Step program .fixed (.live (.arrayNext i arr 1 [] none :: k) vs m)
      (checked i (.error (.unsupported "missing record array initializer"))) :=
  .arrayMissing

-- The load can miss publication. Both continuations in the same program
-- execute further code after the two joins.
example (i : Info) (k : Code) (vs : Stack) (m : Memory) :
    Step program .all (.live (.exec (.publish i "d" "r" 42 true true) :: k) vs m)
      (finishPublication i "d" "r" 42 (.returned 0) k vs m) :=
  .missPublication rfl (MP.eval_sound ⟨42, true, true⟩ false)

private def mark (n : Int) := Expr.call intInfo "mark" [.var refInfo "i", .lit intInfo n]
private def sum (a b : Expr) := Expr.binary intInfo "+" a b
private def marks := sum (sum (mark 1) (mark 2)) (sum (mark 3) (mark 4))
private def marksProgram : Program :=
  let fn : Func := ⟨"mark", [⟨"s", .int, true⟩, ⟨"n", .int, false⟩], .int, .block [
    .eval (.binary refInfo "=" (.var refInfo "s")
      (sum (.binary intInfo "*" (load "s") (.lit intInfo 10)) (load "n"))),
    .ret (some (load "n"))], false⟩
  { funcs := [fn] }
private def marksBefore : State := .live [.eval marks, .drop, .eval (load "i")] [] mem
private def marksTree := CallTree.fork intInfo "+"
  (.fork intInfo "+" (.leaf (mark 1)) (.leaf (mark 2)))
  (.fork intInfo "+" (.leaf (mark 3)) (.leaf (mark 4)))
private def mixed : State :=
  .live (scheduledCalls marksTree [(mark 1, 0), (mark 3, 2), (mark 2, 1), (mark 4, 3)] ++
    [.drop, .eval (load "i")]) [] mem

-- 1324 cannot be obtained by choosing one whole operand first at every node.
private theorem interleaved : Step marksProgram .all marksBefore mixed := by
  exact Step.interleave (tree := marksTree) (i := intInfo) (op := "+")
    (a := sum (mark 1) (mark 2)) (b := sum (mark 3) (mark 4))
    (xs := [(mark 1, 0), (mark 3, 2), (mark 2, 1), (mark 4, 3)]) rfl rfl
    (.cons _ (.swap _ _ [_]))

set_option maxRecDepth 8192 in
example : ∃ t, Reaches marksProgram .fixed marksBefore t ∧ Final t (.normal 1234) :=
  run_sound (fuel := 192) (by decide +kernel)

set_option maxRecDepth 8192 in
example : ∃ t, Reaches marksProgram .all marksBefore t ∧ Final t (.normal 1324) := by
  have h : run marksProgram 192 mixed = some (.normal 1324) := by decide +kernel
  obtain ⟨t, hr, hf⟩ := run_sound (mode := .all) h
  exact ⟨t, .cons interleaved hr, hf⟩

-- Observations and cutoffs are independent. Exhaustion on one path
-- cannot erase a result already obtained on another.
#guard (permutations [0, 1, 2, 3]).length == 24
#guard (orders true [0, 1, 2, 3]).length == 6
#guard (orders true [0, 1, 2, 3]).all (·.head? == some 0)
#guard permutations ([] : List Nat) == [[]]
#guard permutations [1, 1] == [[1, 1], [1, 1]]

private def search (s : State) (nodes fuel arity : Nat) :=
  traverse (successors program arity) nodes fuel s

#guard (search before 500 100 2).complete
#guard (search before 500 100 1).choiceCut
#guard (search before 500 100 1).outcomes.all (fun o => decide (o = .normal 1))
#guard (search before 0 100 2).nodeCut
#guard (search before 30 100 2).nodeCut
#guard !(search before 30 100 2).outcomes.isEmpty
#guard (search before 500 0 2).depthCut
#guard (search before 500 0 2).outcomes.isEmpty
#guard (search (.final (.normal 42)) 1 0 0).complete
#guard (search (.final (.normal 42)) 0 0 0).nodeCut
#guard (search eqState 5 2 0).complete
#guard (search eqState 4 2 0).nodeCut
#guard (search eqState 5 1 0).depthCut
#guard (search eqState 5 2 0).outcomes.length == 2
#guard (successors marksProgram 4 marksBefore).1.length == 25
#guard !(successors marksProgram 3 marksBefore).2
-- The arity check must precede building permutations of a large list.
#guard !(successors program 6
  (.live [.eval (.call intInfo "wide" (List.replicate 100 post))] [] mem)).2

-- Duplicate expressions in different slots remain distinct occurrences.
#guard shuffles ([] : List (List Nat)) == [[]]
#guard shuffles [[1], [], [1]] == [[1, 1], [1, 1]]
#guard shuffles [[1, 2], [3]] == [[1, 2, 3], [1, 3, 2], [3, 1, 2]]
#guard (shuffles [[1, 2], [3, 4]]).length == 6
#guard (shuffles [[1, 2], [3], [4]]).length == 12

private def inner := Expr.call refInfo "g" [.var refInfo "i"]
private def outer := Expr.call intInfo "f" [inner]
private def nestedTree := CallTree.fork intInfo "+" (.leaf outer) (.leaf (mark 3))
private def nestedBefore := State.live [.eval (sum outer (mark 3))] [] mem
private def plan : List CallStage := [.start 0 inner, .start 1 (mark 3), .parent 0 intInfo (.invoke "f")]

example : Step program .all nestedBefore
    (.live [.eval inner, .saveCall nestedTree 0 plan.tail []] [] mem) :=
  Step.nestedOrder (tree := nestedTree) (chains := callChains program nestedTree)
    (schedule := plan) rfl rfl rfl
    (.cons (.cons .nil (.left .nil)) (.left (.right (.left .nil)))) .start

example (v w : Value) : Step program .fixed
    (.live [.saveCall nestedTree 1 [.parent 0 intInfo (.invoke "f")] [(0, v)]] [w] mem)
    (.live [.invoke intInfo "f" [0], .saveCall nestedTree 0 [] [(1, w), (0, v)]] [v] mem) :=
  .saveCall (.result (.parent rfl))

example : Step program .fixed (.live [.saveCall nestedTree 0 [] []] [] mem)
    (invalid "missing call result") := .saveCall .empty

#guard choiceArity program nestedBefore == 3
#guard !(successors program 2 nestedBefore).2
#guard (successors program 3 nestedBefore).1.length == 6
#guard (callChain program 0 (.specialization intInfo "f" [inner]) []).length == 2
#guard (callChain program 0 (.call intInfo "virtual:f" [inner]) []).length == 1
#guard (callChain program 0 (.call intInfo "f" [.cast intInfo "LValueToRValue" inner]) []).length == 3
#guard (callChain program 0 (.call intInfo "pair" [inner, inner]) []).length == 1

-- An implicit load is scheduled between returning the reference and
-- invoking the parent. It must not be hoisted past a materialization.
private def loadChild := Expr.cast intInfo "LValueToRValue" inner
private def castParent (x : Expr) := Expr.call intInfo "f" [x]
private def asUnsigned := Expr.cast {intInfo with ty := .uint} "IntegralCast" loadChild
private def castBefore := State.live [.eval (sum (castParent asUnsigned) (mark 3))] [] mem
#guard choiceArity program castBefore == 5
#guard !(successors program 4 castBefore).2
#guard (successors program 5 castBefore).1.length == 8
#guard (callChain program 0 (castParent (load "i")) []).length == 1
#guard (callChain program 0 (castParent (.cast refInfo "NoOp" inner)) []).length == 3
#guard (callChain program 0 (castParent (.cast refInfo "MaterializeTemporaryExpr" inner)) []).length == 1
#guard (callChain program 0 (castParent (.cast recordInfo "NoOp" inner)) []).length == 1
#guard (callChain program 0 (castParent (.cast intInfo "LValueToRValue"
  (.call refInfo "virtual:g" []))) []).length == 1

example (v : Value) : Step program .fixed
    (.live [.saveCall nestedTree 0 [.parent 0 intInfo (.convert "LValueToRValue")] []] [v] mem)
    (.live [.cast intInfo "LValueToRValue", .saveCall nestedTree 0 [] [(0, v)]] [v] mem) :=
  .saveCall (.result (.convert rfl))

-- Parenthesized aggregates admit no permutation, even with side effects.
private def orderedPair := State.live [.eval (.aggregate recordInfo .parens [post, post])] [] mem
#guard choiceArity program orderedPair == 0
#guard (successors program 0 orderedPair).2
#guard (successors program 0 orderedPair).1.length == 1

-- Malformed typed inputs must not silently skip an omitted field or run
-- a default from a different form. The ordinary frontend supplies both.
private def wrongSuffix (form : AggregateForm) : Bool :=
  let a : Param := ⟨"x", .int, false⟩
  let b : Param := ⟨"y", .int, false⟩
  let r : Record := { name := "C", fields := [a, b], aggregateTails := [((.braces, 1), [(a, post)])] }
  let site : AggregateSite := ⟨r, .unit, [], mem⟩
  match assembleAggregate recordInfo form [post] [] [] (.ok site) with
  | .final (.fault (.unsupported msg)) =>
    msg.endsWith (if form == .braces then "incorrect aggregate default fields"
      else "missing aggregate default initializers")
  | _ => false
#guard wrongSuffix .braces
#guard wrongSuffix .parens

-- A sibling is ready before the read, after the designator has returned.
private def scalarRight := Expr.call intInfo "h" []
private def readLater : Scalar.Context :=
  .left (.free intInfo "+") (.under (.cast intInfo "LValueToRValue") .top) (.atom scalarRight)
private def readPending (v : Value) : Scalar.Term :=
  .one (.cast intInfo "LValueToRValue") (.done v)

example : Step program .all (.live [.eval (sum loadChild scalarRight)] [] mem)
    (.live [.eval (.var refInfo "i"), .resumeScalar
      (.left (.free intInfo "+") (.under (.cast intInfo "LValueToRValue")
        (.under (.invoke refInfo "g") .top)) (.atom scalarRight))] [] mem) := by
  apply Step.scalarOrder (t := (Scalar.lower? program (sum loadChild scalarRight)).getD (.done .unit))
    (a := .eval (.var refInfo "i")) rfl (Scalar.region_iff.mp rfl)
  exact .left (.under (.under .atom))

example (v : Value) : Step program .all (.live [.resumeScalar readLater] [v] mem)
    (.live [.eval scalarRight, .resumeScalar
      (.right (.free intInfo "+") (readPending v) .top)] [] mem) :=
  Step.scalarNext (a := .eval scalarRight) rfl (.right (.free rfl) .atom)

example (v : Value) : Step program .fixed (.live [.resumeScalar readLater] [v] mem)
    (.live [.cast intInfo "LValueToRValue", .resumeScalar
      (.left (.free intInfo "+") .top (.atom scalarRight))] [v] mem) :=
  .resumeScalar (.next (a := .apply (.cast intInfo "LValueToRValue") v) (.left .apply))

#guard (successors program 0 (.live [.resumeScalar readLater] [.num 0] mem)).1.length == 2
#guard (Scalar.lower? program (sum post (load "i"))).isNone
#guard (Scalar.lower? program (.call intInfo "pair" [inner, inner])).isNone
#guard (Scalar.lower? program (.cast refInfo "MaterializeTemporaryExpr" inner)).isNone
#guard (Scalar.lower? program (.call refInfo "virtual:g" [])).isNone

-- A partial witness can coexist with a pending or witnessed fault.
private def partialFault := explore (Examples.orderFault true) 70 160 5
private def mixedFault := explore (Examples.orderFault true) 100 160 5
#guard assess partialFault 42 == ⟨.reachable, .inconclusive, .inconclusive⟩
#guard assess mixedFault 42 == ⟨.reachable, .reachable, .inconclusive⟩
#guard (assess partialFault 17).normal == .inconclusive
#guard assess (explore Examples.tiny 32 32 5) 17 == ⟨.excluded, .excluded, .excluded⟩

-- The native byte is hypothetical. These records exercise the review
-- gate without asserting that a compiler ever produced the wrong value.
private def inspected : Comparison.Review :=
  { scope := .fragment "constant return", reading := .specified,
    target := "x86-64 Linux LP64, zero to 255", translation := "reviewed literal 42",
    definedness := "hosted main returning 42" }
private def flag (b : Comparison.Review) (r : Exploration) :=
  Comparison.potential b r [42] 17
private def clean := explore Examples.tiny 32 32 5
#guard flag inspected clean
#guard !flag {} clean
#guard !flag {inspected with scope := .incomplete "unknown callee"} clean
#guard !flag {inspected with reading := .ambiguous "open wording"} clean
#guard !flag {inspected with reading := .implementationDefined ""} clean
#guard flag {inspected with reading := .implementationDefined "reviewed LP64 choice"} clean
#guard !flag {inspected with translation := ""} clean
#guard !flag {inspected with target := ""} clean
#guard !flag {inspected with definedness := ""} clean
#guard !flag inspected {clean with depthCut := true}
#guard !flag inspected {clean with nodeCut := true}
#guard !flag inspected {clean with choiceCut := true}
#guard !flag inspected {outcomes := [.normal 42, .fault (.ub "fault")]}
#guard !flag inspected {outcomes := [.normal 42, .fault (.unsupported "gap")]}
#guard !flag inspected {outcomes := [.normal 42, .terminated "uncaught"]}
#guard !flag inspected {outcomes := [.normal 42, .normal 298]}
#guard !Comparison.potential inspected clean [42, 43] 17
#guard !Comparison.potential inspected clean [42] 42
#guard !Comparison.potential inspected {} [] 17
