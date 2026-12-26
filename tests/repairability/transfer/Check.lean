import Theseus.Repairability.Transfer

open Theseus Theseus.Repairability

private def info : Info := ⟨.int,.prvalue,"call"⟩
private def call (name : String) : State := .live [.invoke info name []] [] {}
private def f (name : String) : Func := ⟨name,[],.int,.ret (some (.lit info 1)),false⟩
private def prog : Program := { funcs := [f "target", f "helper", f "other"] }
private def edits := ["other","target"]

-- Prefix replay stops before consuming the old target body. Receiver
-- dispatch cannot be whitelisted by comparing a virtual call spelling.
example : stable edits (call "target") = false := by decide +kernel
example : stable edits (call "other") = false := by decide +kernel
example : stable edits (call "virtual:helper") = false := by decide +kernel
example : stable edits (call "helper") = true := by decide +kernel

-- One and the same transition is a legal step for every replacement.
example (body : String → Stmt) :
    Step (replaceBodies prog edits body) .all (call "helper")
      (invoke prog info "helper" [] [] [] {}) :=
  transfer (arity := 2) (by decide +kernel) (.head _) body

-- Evaluation of arguments is still replayable even when the *callee*
-- can be edited. In particular this step takes the non-default order.
private def args : List Expr := [.lit info 2, .lit info 3]
private def before : State := .live [.eval (.call info "target" args)] [] {}
example (body : String → Stmt) :
    Step (replaceBodies prog edits body) .all before
      (.live (callCode info "target" args.zipIdx.reverse) [] {}) :=
  transfer (arity := 2) (by decide +kernel) (.tail _ (.head _)) body

example : stable edits (.live [.free info false] [.ptr .null] {}) = true := by decide +kernel

#print axioms Theseus.Repairability.transfer
