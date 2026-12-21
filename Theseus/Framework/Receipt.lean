import Theseus.Framework.Revalidate

/-! Data-only exchange for the finite revalidation language. The
    consumer supplies the plan and every typed premise. An instruction
    can select an existing entry by ordinal. It cannot name or execute
    a new tactic, change a binder or construct a proof. -/
namespace Theseus.Framework.Revalidate.Plan

/-- Obtain operands from the actual typed trace. Each search consumes
    one ordinal in preorder. A missing entry is a failed candidate. -/
def readBack : (p : Plan) → p.Inputs → List Nat → Option (p.Answer × List Nat)
  | .site .., focus, rest => some (focus, rest)
  | .call _, row, rest => some (row, rest)
  | .layout _, rows, rest => some (rows, rest)
  | .search _, _, [] => none
  | .search _, policy, i :: rest => do
    let winner ← policy.rules[i]?
    return (some winner,rest)
  | .both l r, (a,b), steps => do
    let (x,middle) ← l.readBack a steps
    let (y,rest) ← r.readBack b middle
    return ((x,y),rest)

/-- Find the ordinal of an already computed answer in its recorded
    rule table. Only the producer walks candidates. -/
def encode : (p : Plan) → p.Inputs → p.Answer → Option (List Nat)
  | .site .., _, _ | .call _, _, _ | .layout _, _, _ => some []
  | .search _, _, none => none
  | .search _, policy, some c => do
    let idx := policy.rules.findIdx (fun e => decide (e = c))
    guard (idx < policy.rules.length)
    return [idx]
  | .both l r, (a,b), (x,y) => do
    let u ← l.encode a x
    let v ← r.encode b y
    return u ++ v

variable {Δ : Type} {p : Plan} {law : Law Δ p}
  {v w : World Δ} {r : Receipt Δ p} {tape : List Nat}

/-- The tape supplies no validity evidence. All typed reads, including
    absences, are rechecked under the final current substitutions. -/
structure Loaded (r : Receipt Δ p) (tape : List Nat) : Prop where
  exactEnd : p.readBack r.inputs tape = some (r.answer,[])

theorem Loaded.current (file : Loaded r tape) (now : Matches w r) :
    p.readBack (p.capture w) tape = some (r.answer,[]) := by
  rw [now.reads]
  exact file.exactEnd

theorem Loaded.unique {other : p.Answer} {rest : List Nat} (file : Loaded r tape)
    (now : Matches w r) (ran : p.readBack (p.capture w) tape = some (other,rest)) :
    other = r.answer ∧ rest = [] :=
  Prod.mk.inj (Option.some.inj (ran.symm.trans (file.current now)))

/-- Revalidation neither reruns rule ranking nor infers agreement from
    the ordinal. The previously checked winner is essential. -/
theorem Checked.reopen (old : Checked law v r) (now : Matches w r) (file : Loaded r tape)
    (facts : law.premise w.args) :
    p.readBack (p.capture w) tape = some (p.resolve w,[]) ∧
      p.resolve w = r.answer ∧ p.Complete r.answer ∧ law.result w.args r.answer := by
  have result := old.use now facts
  exact ⟨by rw [result.1]; exact file.current now,result⟩

/-- Require the selected answer to come from this exact sequence.
    A different valid candidate, or an unconsumed suffix, cannot qualify. -/
theorem Checked.fromTape {ans : p.Answer} (old : Checked law v r) (now : Matches w r)
    (file : Loaded r tape) (read : p.readBack (p.capture w) tape = some (ans,[]))
    (facts : law.premise w.args) :
    p.resolve w = ans ∧ p.Complete ans ∧ law.result w.args ans := by
  rw [(file.unique now read).1]
  exact (old.reopen now file facts).2

theorem Loaded.reject (bad : p.readBack r.inputs tape ≠ some (r.answer,[])) :
    ¬Loaded r tape := fun h => bad h.exactEnd

end Theseus.Framework.Revalidate.Plan
