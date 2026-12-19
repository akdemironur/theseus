"""Render small C++20 reference clients and symbolic public-rule proofs.

Shape affects implementation only. Predictions use the mathematical
operation and caller inputs. No translated terms or traces enter the oracle.
"""


def check(family, shape, n, k):
    if (family not in ("reference", "framed", "branch") or shape not in range(4)
            or not 2 <= n <= 20 or not 1 <= k <= 7):
        raise ValueError("outside the reviewed scalar fragment")


def caller_input(family, n, k):
    return n + k % 3 - 1 if family == "branch" else n


def answer(family, n, k):
    if family == "branch":
        x = caller_input(family, n, k)
        return 3 * (x + k if x < n else x - 1)
    if family == "framed":
        return 3 * n + 6 * k - 2
    return 2 * (n + k) - 1


def updates(shape, k):
    # Number of statements drives cpp_store, never the specified result.
    return (
        ([f"x = x + {k};"], "x - 1"),
        ([f"x = x + {k-1};"] if k > 1 else [], "x++"),
        (["++x;", f"x = {k-1} + x;"], "x - 1"),
        ([f"x = x + {k};", "--x;", "x++;"], "x - 1"),
    )[shape]


def source(family, shape, n, k):
    check(family, shape, n, k)
    if family == "branch":
        arms = (
            f"if (x < {n}) x = x + {k}; else x = x - 1;",
            f"if (x >= {n}) --x; else x = {k} + x;",
            f"if ({n} > x) {{ x = x + {k}; }} else {{ x--; }}",
            f"if ({n} <= x) {{ x = x - 1; }} else {{ x = {k} + x; }}",
        )
        body = [arms[shape]]
        returned = "x * 2"
    else:
        body, returned = updates(shape, k)
    main = [f"int x = {caller_input(family, n, k)};"]
    if family == "framed":
        main += [f"int y = {k};", "int a = f(x);", "int b = f(x);", "return a + b + x + y;"]
    else:
        main += ["int a = f(x);", "return a + x;"]
    lines = ["int f(int& x) {", *("  " + s for s in body), f"  return {returned};",
             "}", "int main() {", *("  " + s for s in main), "}"]
    return "\n".join(lines) + "\n"


def linear_body(shape, k, test_range=False):
    writes, _ = updates(shape, k)
    steps = ["  cpp_store"] * len(writes) + ["  cpp_return"]
    lines = ["  intro x h", "  obtain ⟨lo, hi⟩ := h", "  cpp_function"]
    for i, step in enumerate(steps):
        lines.append(step)
        if i == 0 and test_range:
            lines.extend([f"  · guard_target = Fits (x + {first_addend(shape, k)})",
                          "    fail_if_success (clear hi; cpp_range)",
                          "    cpp_range"])
        elif i < len(writes):
            lines.append("  · cpp_range")
    if shape == 1 and not (test_range and k == 1):
        before = "x" if k == 1 else f"x + {k-1}"
        lines.append(f"  guard_target = Fits ({before} + 1)")
    lines.append("  all_goals cpp_range")
    return "\n".join(lines)


def branch_body(shape, n):
    lines = ["  intro x h", "  obtain ⟨lo, hi⟩ := h", "  cpp_function", "  cpp_if cond"]
    for hit in (True, False):
        below = hit == (shape in (0, 2))
        test, lemma = ("", "ite_eq_left") if below else ("¬ ", "ite_eq_right")
        lines.extend([f"  · have arm : {test}x < {n} := by omega",
                      f"    simp only [{lemma} arm]",
                      "    cpp_store", "    · cpp_range", "    cpp_return <;> cpp_range"])
    return "\n".join(lines)


def caller_body(family, x, control=None):
    steps = ["  cpp_main", "  cpp_local cell"]
    if family == "framed":
        steps.append("  cpp_local other")
        if control == "alias":
            steps.extend(["  have rejected : ¬(cell.addr.block ≠ cell.addr.block) := fun h => h rfl",
                          "  fail_if_success cpp_use (spec _ admissible) framing cell"])
        steps.append("  cpp_use (spec _ admissible) framing other")
        if control == "stale":
            steps.extend([f"  have rejected : update {x} ≠ {x} := by unfold update; decide",
                          "  fail_if_success cpp_use (spec _ admissible)"])
        steps.append("  cpp_use (spec _ second)")
    else:
        steps.append("  cpp_use (spec _ admissible)")
    return "\n".join([*steps, "  cpp_finish"])


def proof(family, shape, n, k):
    check(family, shape, n, k)
    x, z = caller_input(family, n, k), answer(family, n, k)
    if family == "branch":
        domain = "0 ≤ x ∧ x ≤ 100"
        update = f"if x < {n} then x + {k} else x - 1"
        result = "update x * 2"
        witnesses = f"""
theorem both_arms : (∃ x, Domain x ∧ x < {n}) ∧ (∃ x, Domain x ∧ ¬ x < {n}) :=
  ⟨⟨{n-1}, by unfold Domain; decide⟩, ⟨{n}, by unfold Domain; decide⟩⟩
"""
        body = branch_body(shape, n)
    else:
        domain = f"Fits x ∧ x + {k} ≤ 2147483647"
        update = f"x + {k}"
        result = "update x - 1"
        witnesses = ""
        if family == "framed":
            witnesses = f"""
theorem second : Domain {n+k} := by unfold Domain Fits; decide
"""
        body = linear_body(shape, k)

    return f"""
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def Domain (x : Int) : Prop := {domain}
def update (x : Int) : Int := {update}
def Spec : Prop :=
  ∀ x : Int, Domain x → cpp_ref program "f" [x ↦ update x] returns {result}

theorem admissible : Domain {x} := by unfold Domain; cpp_range
theorem inhabited : ∃ x, Domain x := ⟨_, admissible⟩
{witnesses}
theorem caller (spec : Spec) : VerifiedMain program (· = {z}) (fun _ => False) := by
{caller_body(family, x)}

theorem implementation : Spec := by
  unfold Spec update
{body}

theorem verified : VerifiedMain program (· = {z}) (fun _ => False) :=
  Linked.close (Linked.empty.extend (fun _ => implementation)) (fun env => caller env.2)

theorem safe (s : State) (path : Reaches program .all (initial program) s) :
    match s with
    | .live .. => ∃ t, Step program .all s t
    | .final (.normal z) => z = {z}
    | .final (.terminated _) => False
    | .final (.fault _) => False := by
  have ok := adequacy verified s path
  cases s with
  | live => exact ok
  | final o => cases o <;> exact ok

theorem witness : OutcomeOf program (.normal {z}) :=
  initial_sound (fuel := 400) (normal_eq (by decide +kernel))
"""


def first_addend(shape, k):
    return (k, max(1, k - 1), 1, k)[shape]


def controls(family, shape, n, k):
    check(family, shape, n, k)
    z = answer(family, n, k)
    if family == "framed":
        return {name: f"""
theorem reject_{name} (spec : Spec) :
    VerifiedMain program (· = {z}) (fun _ => False) := by
{caller_body(family, n, name)}
""" for name in ("stale", "alias")}

    if family != "reference":
        return {}

    # The caller observes both components. Shifting only one yields a
    # closed false postcondition refuted by the independent execution.
    cases = {}
    for name, cell, value in (("return", n+k, n+k), ("cell", n+k+1, n+k-1)):
        cases[name] = f"""
theorem reject_{name} : ¬(cpp_ref program "f" [{n} ↦ {cell}] returns {value}) := by
  intro bad
  have wrong : VerifiedMain program (· = {z+1}) (fun _ => False) := by
    cpp_main
    cpp_local cell
    cpp_use bad
    cpp_finish
  exact (by decide : ({z} : Int) ≠ {z+1}) (wrong.outcome witness)
"""
    d = first_addend(shape, k)
    cases["range"] = f"""
theorem reject_range : ¬(∀ x : Int, Fits x → Fits (x + {d})) := by
  intro all
  exact (by unfold Fits; decide : ¬Fits (2147483647 + {d})) (all 2147483647 (by cpp_range))

theorem probe_range : Spec := by
  unfold Spec update
{linear_body(shape, k, True)}
"""
    return cases
