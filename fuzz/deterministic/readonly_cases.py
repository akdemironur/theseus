"""Public read-only property. Decode the locked search triples independently of its old API."""
from dataclasses import dataclass

ORDERS = ("ank", "kan", "nka", "nak", "kna", "akn", "nka", "kan")
ROLES = ("Program", "ScalarReturn", "Contract", "Caller", "Body", "Link", "Audit")
BOUNDARIES = ((0, 0, 0), (1, 255, 24), (2, 0, 20), (3, 228, 17),
              (4, 0, 20), (5, 255, 23), (6, 213, 21), (7, 228, 20))
HEADER = """open Theseus Framework Framework.Buffer.Scalar Logic
namespace Query
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
"""


@dataclass(frozen=True)
class Input:
    shape: int
    packed: int
    selector: int

    def __post_init__(self):
        for value, limit in zip(self.triple(), (8, 256, 125)):
            if type(value) is not int or not 0 <= value < limit:
                raise ValueError("invalid Ephyra search triple")

    def triple(self):
        return self.shape, self.packed, self.selector

    @property
    def ordered(self):
        return self.shape >= 4

    @property
    def order(self):
        return ORDERS[self.shape]

    @property
    def length(self):
        return self.selector // 5 % 5

    @property
    def key(self):
        return self.selector % 5

    @property
    def name(self):
        return f"view_{self.selector // 25}"

    @property
    def symbol(self):
        types = "".join("PKi" if x == "a" else "i" for x in self.order)
        return f"_Z{len(self.name)}{self.name}{types}"

    @property
    def array(self):
        cells = [(self.packed >> (2 * i)) & 3 for i in range(4)]
        return sorted(cells) if self.ordered else cells

    def oracle(self):
        # Sum a histogram, or count all elements preceding the monotone cut.
        values = self.array[:self.length]
        histogram = [values.count(x) for x in range(5)]
        if self.ordered:
            return sum(histogram[:self.key + self.shape % 2])
        if self.shape % 2:
            return sum(histogram[:self.key])
        return histogram[self.key]

    def source(self):
        params = dict(a="const int* items", n="int n", k="int pivot")
        args = dict(a="cells", n=str(self.length), k=str(self.key))
        names = ", ".join(params[x] for x in self.order)
        actual = ", ".join(args[x] for x in self.order)
        reverse = bool(self.shape & 2)
        if self.ordered:
            guard = "end > begin" if reverse else "begin < end"
            test = ("items[at] < pivot", "items[at] <= pivot",
                    "pivot <= items[at]", "pivot < items[at]")[self.shape - 4]
            low, high = "begin = at + 1;", "end = at;"
            first, second = (high, low) if reverse else (low, high)
            loop = f"""    int begin = 0;
    int end = n;
    int at = 0;
    while ({guard}) {{
        at = begin + (end - begin) / 2;
        if ({test})
            {first}
        else
            {second}
    }}
    return begin;"""
        else:
            guard = "n > cursor" if reverse else "cursor < n"
            test = ("items[cursor] == pivot", "items[cursor] < pivot",
                    "pivot == items[cursor]", "pivot > items[cursor]")[self.shape]
            loop = f"""    int total = 0;
    int cursor = 0;
    while ({guard}) {{
        if ({test})
            ++total;
        ++cursor;
    }}
    return total;"""
        return f"""int {self.name}({names}) {{
{loop}
}}

int main() {{
    int cells[4]{{{', '.join(map(str, self.array))}}};
    return {self.name}({actual});
}}
"""

    @property
    def domain(self):
        return "xs.length ≤ 2147483647" + (" ∧ xs.Pairwise (· ≤ ·)" if self.ordered else "")

    def objective(self, changed=False):
        strict = bool(self.shape % 2) ^ changed
        if self.ordered:
            return f"xs.findIdx (fun x => decide (k {'<' if strict else '≤'} x))"
        return "xs.countP (fun x => decide (x < k))" if strict else "xs.count k"

    def body(self, changed=False):
        return "import Theseus.Framework.ScalarInfer\nimport Program\n" + HEADER + f"""
cpp_readonly program "{self.symbol}"
  requires (fun xs _ => {self.domain})
  ensures (fun xs k => {self.objective(changed)})
end Query
"""

    def contract(self):
        operands = dict(a=".ptr a", n=".int n", k=".int k")
        layout = ", ".join(operands[x] for x in self.order)
        slots = 6 if self.ordered else 5
        return "import Program\nimport Theseus.Framework.ScalarCall\n" + HEADER + f"""
def chosen := cpp_select% (definition program "{self.symbol}")
def result (xs : List Int) (k : Int) : Int := {self.objective()}
def Public := Contract program "{self.symbol}"
  (layoutOf chosen fun a n k => [{layout}])
  (fun xs _ => {self.domain}) (fun _ => {slots}) result
end Query
"""

    def proposition(self, changed=False):
        return f"VerifiedMain program (· = result ({self.array}.take {self.length}) {self.key + int(changed)}) (fun _ => False)"

    def caller(self, changed=False):
        values = [("Eval.cast (ready.decay rfl (by decide) rfl) (by decide) rfl" if x == "a" else "Eval.lit") for x in self.order]
        reads = ".nil"
        for v in reversed(values):
            reads = f".cons ({v}) ({reads})"
        return "import Contract\nimport ScalarReturn\n" + HEADER + f"""
open Framework.Buffer.Caller
theorem caller (provider : Public) : {self.proposition(changed)} := by
  apply verify
  case entry => rfl
  apply Main.array
  case cert => rfl
  case size => decide
  case positive => decide
  case fits =>
    intro z h
    simp [contents] at h
    unfold Fits
    omega
  unfold Public at provider
  apply ClientPlan.returnQuery provider {self.length} {self.key + int(changed)}
  case bound => decide
  case valid => decide
  case room => decide
  intro m ready _
  first | exact {reads} | fail "call operands disagree with the imported arguments"
end Query
"""

    def link(self):
        return "import Caller\nimport Body\n" + HEADER + f"""
theorem implementation : Public := correct
theorem checked : {self.proposition()} := caller implementation
end Query
"""

    def audit(self):
        laws = ("``halfDiff, ``partitionAt, ``Run.localWrite" if self.ordered else
                "``countPStep, ``countPPrefix, ``Run.increase" if self.shape % 2 else
                "``countStep, ``countPrefix, ``Run.increase")
        return "import Link\nimport tests.framework.AuditParts\n" + HEADER + f"""
example : VerifiedMain program (· = {self.oracle()}) (fun _ => False) := checked
example : Public := correct

#print axioms correct
#print axioms caller
#print axioms implementation
#print axioms checked
end Query

open Lean Theseus Tests Framework.Buffer Framework.Buffer.Scalar
set_option maxHeartbeats 16000000 in
run_meta do
  let env ← getEnv
  let bad := [``Theseus.run, ``OutcomeOf, ``Reaches, ``adequacy, `Demo, `Theseus.Applications,
    ``Runs.write, ``Logic.Indexed.slice.update]
  let call := [``Caller.ClientPlan.returnQuery, ``Caller.verify, ``Caller.Main.array,
    ``Scalar.Contract.call, ``wp_call_args, ``call_args_order, ``Caller.cleanup,
    ``Logic.Indexed.slice.split, ``Logic.Indexed.slice.join, ``Query.Public, ``Query.program]
  let steps := [``Query.program, ``Query.inferred, ``Query.objective, ``Scalar.implement,
    ``Run.loop, ``Run.branch, ``Reads.atIndex, ``Run.returnInt, ``bindAll, {laws}]
  checkParts env [`Program, `ScalarReturn, `Contract, `Body, `Caller, `Link] bad
    [``Query.caller, ``Query.implementation, ``Query.checked]
  checkPass env [``Query.caller] ([``Query.correct, ``Query.inferred, ``Scalar.implement] ++ bad) call
  checkPass env [``Query.correct] ([``Query.Public, ``Query.caller, ``Query.checked] ++ bad) steps
  checkPass env [``Query.checked] bad ([``Query.caller, ``Query.implementation, ``Query.correct] ++ call ++ steps)
"""
