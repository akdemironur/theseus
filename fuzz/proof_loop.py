"""Render the two implementations of one counted increment contract."""


def source(n: int, k: int, prefix: bool) -> str:
    if not (0 <= n <= 249 and 0 <= k <= 3 and n + k <= 2**31 - 1 and n + 2 * k <= 255):
        raise ValueError("counted loop exceeds the literal, search or exit bounds")
    update = "return ++value;" if prefix else "value = value + 1; return value;"
    return f"""int bump(int& value) {{ {update} }}
int bump_many(int& cell, int remaining) {{
    while (remaining > 0) {{
        bump(cell);
        --remaining;
    }}
    return cell;
}}
int main() {{
    int start = {n};
    int rounds = {k};
    int result = bump_many(start, rounds);
    return result + rounds;
}}
"""


def proof(n: int, k: int, prefix: bool, *, baseline: bool = False) -> str:
    """Baseline uses the pre-campaign API on exactly the same translation."""
    rule = "counted_loop" if baseline else "counted_loop_canonical"
    caller = f"""  obtain ⟨d, code, fn, initialX, count⟩ := mainSource
  cpp_apply (counted_main (z := {n+k}) code)
  · cpp_range
  · cpp_range
  · rw [fn, initialX, count]
    cpp_apply (spec {n} {k}) <;> cpp_range
  · cpp_range
  · omega""" if baseline else """  exact many_client_at mainSource admissible spec"""
    update = """  cpp_return
  cpp_range""" if prefix else """  cpp_store
  · cpp_range
  cpp_return <;> rfl"""
    return f"""
def Domain (n k : Int) : Prop :=
  Fits n ∧ 0 ≤ k ∧ k ≤ 2147483647 ∧ Fits (n+k) ∧ Fits (n+2*k)

theorem admissible : Domain {n} {k} := by unfold Domain Fits; decide

theorem inhabited : ∃ n k, Domain n k := ⟨_, _, admissible⟩

theorem mainSource : LoopMainSyntax program "bump_many" {n} {k} := by
  cpp_check_counted_main

theorem caller (spec : ManySpec program) :
    VerifiedMain program (· = {n+2*k}) (fun _ => False) := by
{caller}

def Inc : Prop :=
  ∀ n : Int, Fits n → n < 2147483647 →
    cpp_ref program "bump" [n ↦ n+1] returns n+1

theorem loopSource : LoopSyntax program "bump_many" "bump" := by cpp_check_loop

theorem implementation (bump : Inc) : ManySpec program := by
  obtain ⟨d, code, fn, callee⟩ := loopSource
  intro n k fits nonneg bound finish
  change CountEffect program (countedName "bump_many") n k (n+k)
  rw [← fn]
  cpp_loop ({rule} code fits nonneg bound) invariant (fun r => n + k - r)
  · guard_target = n + k - ↑k.toNat = n
    omega
  · omega
  · intro r within
    rw [callee, show n + k - (r : Int) = n + k - (↑(r+1) : Int) + 1 by omega]
    exact bump (n + k - ↑(r+1)) (by cpp_range) (by cpp_range)

theorem increment : Inc := by
  intro n fits upper
  cpp_function
{update}

theorem verified : VerifiedMain program (· = {n+2*k}) (fun _ => False) :=
  Linked.link increment implementation caller

theorem safe (s : State) (path : Reaches program .all (initial program) s) :
    match s with
    | .live .. => ∃ t, Step program .all s t
    | .final (.normal z) => z = {n+2*k}
    | .final (.terminated _) | .final (.fault _) => False := by
  cases s with
  | live => exact adequacy verified _ path
  | final o => cases o <;> exact adequacy verified _ path

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem witness : OutcomeOf program (.normal {n+2*k}) :=
  initial_sound (fuel := 500) (normal_eq (by decide +kernel))
"""


def controls(n: int, k: int, prefix: bool) -> dict[str, str]:
    # The first subgoal of cpp_loop is the initialization equation. Refute
    # it independently, then probe the rule on the same translated loop.
    return {"wrong_invariant": f"""
theorem reject_wrong_invariant :
    ¬ ((fun r : Nat => ({n} : Int) + {k} - r + 1) (Int.toNat {k}) = {n}) := by
  guard_target = ¬ (({n} : Int) + {k} - ↑(Int.toNat {k}) + 1 = {n})
  decide

theorem probe_wrong_invariant (bump : Inc) :
    CountEffect program (countedName "bump_many") {n} {k} ({n}+{k}) := by
  obtain ⟨d, code, fn, callee⟩ := loopSource
  obtain ⟨fits, nonneg, bound, finish, _⟩ := admissible
  rw [← fn]
  fail_if_success
    cpp_loop (counted_loop_canonical code fits nonneg bound)
      invariant (fun r => {n} + {k} - r + 1)
    focus decide
  rw [fn]
  exact implementation bump {n} {k} fits nonneg bound finish
"""}
