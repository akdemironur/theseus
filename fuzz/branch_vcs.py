"""Generated nested reference updates and selective VC replay. Ephyra is opt-in."""
from argparse import ArgumentParser
import os
from pathlib import Path
import sys
from tempfile import mkdtemp

from effect_clients import stream, EDGES
from proof_campaign import checked, execute
from source_views import ROOT, check_axioms, digest, lean, run, setup, write

sys.path.append(str(ROOT / 'tests'))
from framework_branch_vcs import TESTS, exercise


def provider(folder, record, answer):
    cmd = [os.environ['THESEUS'], 'import', 'case.cpp', 'Program.lean',
           '--name', 'Check.program', '--link', 'nested.hpp']
    run(folder, record, 'write', *cmd, '--write')
    run(folder, record, 'read', *cmd)
    lean(folder, record, 'Program')
    lean(folder, record, 'Caller', f"""import Program
import Theseus.Framework
namespace Check
open Theseus Theseus.Logic
theorem caller (rule : ∀ x : Int, Fits x →
    cpp_ref program "adjust" [x ↦ if x < 1 then x+1 else x] returns (if x < 1 then x+1 else x)) :
    VerifiedMain program (· = {answer}) (fun _ => False) := by cpp_client
end Check
""")
    lean(folder, record, 'Link', f"""import Caller
import BranchProof
namespace Check
open Theseus Theseus.Logic
theorem header : Header.Linked src program := by constructor <;> first | rfl | decide
theorem linked : VerifiedMain program (· = {answer}) (fun _ => False) := caller (whole header)
end Check
""")
    lean(folder, record, 'Witness', f"""import Program
import Theseus.Library.Execution
namespace Check
open Theseus
theorem witness : OutcomeOf program (.normal {answer}) :=
  Library.Execution.witness 2000 (by decide +kernel)
end Check
""")
    checks = (ROOT / 'tests/LogicDependencies.lean').read_text()
    traversal = checks[checks.index('private def dependencies'):checks.index('/-- A public tactic')]
    code = """import Link
import Witness
import Lean
open Lean Theseus Theseus.Logic
""" + traversal + f"""
run_cmd Lean.Elab.Command.liftCoreM do
  importBarrier [`Caller] [`Header,`BranchProof,`Link,`Witness]
  importBarrier [`Witness] [`Caller,`Header,`Link,`BranchProof]
  importBarrier [`BranchProof] [`Program,`Caller,`Witness,`Link]
  let banned := [`Theseus.run,`Theseus.explore,`Theseus.traverse,`Theseus.Steps,`Theseus.Reaches,
    `Theseus.OutcomeOf,`Theseus.Logic.adequacy,`Theseus.Applications,`Theseus.Logic.Witnesses]
  audit "caller" [``Check.caller] (`Check.whole :: banned) [``Check.program,``RefSpec]
  audit "application" [``Check.linked] banned
    [``Check.src,``Check.header,``Check.whole,``Check.caller,``Check.program]
  audit "witness" [``Check.witness] [``Check.linked,``Check.whole,``VerifiedMain]
    [``Check.program,``initial_sound]

namespace Check
theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal {answer} :=
  ⟨linked.only, fun h => h.symm ▸ witness⟩
#print axioms caller
#print axioms header
#print axioms linked
#print axioms witness
#print axioms exactResult
end Check
"""
    if check_axioms(code, lean(folder, record, 'Final', code), 'Check') != 5:
        raise ValueError('missing link audit')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--boundaries', action='store_true')
    args = parser.parse_args()
    if not os.getenv('EPHYRA_TESTS'):
        parser.error('set EPHYRA_TESTS explicitly')
    work = Path(mkdtemp(prefix='theseus-branch-')).resolve()
    print(work, flush=True)
    setup(work)
    checked('cargo', 'build', '--locked', '--manifest-path', 'fuzz/Cargo.toml',
            '--example', 'effect_clients', '--example', 'proofs')
    seed, n = os.getenv('EPHYRA_SEED', '71024401'), int(os.environ['EPHYRA_TESTS'])
    settings = dict(SEED=seed, TESTS=n)
    if replay := os.getenv('EPHYRA_REPLAY'):
        settings['REPLAY'] = replay
    cases = stream('draw', **settings)
    if len(cases) != n + int(bool(replay)):
        parser.error('missing generated input')
    if args.boundaries:
        cases.extend(EDGES)
    if not cases:
        parser.error('empty selection')
    proof = (TESTS / 'BranchProof.lean').read_text()
    origin = (TESTS / 'nested.hpp').read_text()
    summary = dict(driver=digest(Path(__file__).read_text()), source=digest(origin),
                   proof=digest(proof), settings=settings, cases=cases, failed={}, passed=[])
    write(work / 'summary.json', summary)
    for i, c in enumerate(cases):
        # Place the one call on the update, inner miss or outer miss path.
        c.prediction()
        limit = 2 + c.calls
        formal = f'arg{c.style}'
        init = (0, 1, limit, limit+c.initial)[c.form]
        answer = max(init, 1)
        if not 2 < limit <= 18 or not 1 <= answer <= 22:
            raise ValueError('outside byte model')
        header = '\n' * c.order + origin.replace('x', formal).replace(' < 2', f' < {limit}')
        header = header.replace('  ', ' ' * (1+c.style % 8))
        main = ('#include "nested.hpp"\nint main() {\n'
                f'  int cell = {init};\n  int out = adjust(cell);\n  return out;\n}}\n')
        folder = work / str(i)
        record = dict(spec=dict(initial=init, threshold=limit, allowed=[answer]),
                      case=dict(family='branch', input=c), header=digest(header), source=digest(main))
        try:
            record['routes'] = exercise(folder, header, proof, limit, formal)
            (folder / 'case.cpp').write_text(main)
            execute(folder, [answer], record, link=('--link', 'nested.hpp'))
            provider(folder, record, answer)
            summary['passed'].append(i)
            print(i, c, answer, 'proved and witnessed', flush=True)
        except Exception as error:
            summary['failed'][i] = str(error)
            print(i, c, str(error)[:500], flush=True)
        write(folder / 'application.json', record)
        write(work / 'summary.json', summary)
    if summary['failed']:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
