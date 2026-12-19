"""Check nested branch paths and in-place replay on fresh native headers."""
import json
import os
from pathlib import Path
import sys
from tempfile import mkdtemp

sys.path.insert(0, str(Path('fuzz').resolve()))
from source_views import ROOT, check_axioms, digest, lean, run, write

TESTS = ROOT / 'tests/framework'


def audit():
    checks = (ROOT / 'tests/LogicDependencies.lean').read_text()
    traversal = checks[checks.index('private def dependencies'):checks.index('/-- A public tactic')]
    return """import BranchProof
import Lean
open Lean Theseus Theseus.Logic
""" + traversal + """
run_cmd Lean.Elab.Command.liftCoreM do
  let banned := [`Theseus.run,`Theseus.explore,`Theseus.traverse,`Theseus.Reaches,
    `Theseus.OutcomeOf,`Theseus.Examples,`Theseus.Applications,`Theseus.Trial,`Theseus.Logic.Witnesses]
  for root in [``Check.whole,``Check.replay] do
    audit "branch VC" [root] banned
      [``Check.src,``Framework.Fallthrough.branch,``Framework.Fallthrough.scope,
       ``Framework.Fallthrough.resume,``Framework.Fallthrough.update,``To.leave,``Source.Updates.inc]

namespace Check
#print axioms whole
#print axioms replay
end Check
"""


def packets(log, n):
    if log.count('error:') != n or log.count('error: unsolved goals') != n:
        raise ValueError('unexpected diagnostics '+log[:400])
    for line in log.splitlines():
        if line.startswith('{"obligations":'):
            packet = json.loads(line)
            if packet['schema'] != 1:
                raise ValueError('unexpected schema')
            yield packet['remaining'], packet['obligations']


def exercise(folder, text, proof, threshold=2, formal="x"):
    folder.mkdir()
    record = dict(source=digest(text), proof=digest(proof))
    cli = Path(os.getenv('THESEUS', ROOT / '.lake/build/bin/theseus')).resolve()
    try:
        (folder / 'nested.hpp').write_text(text)
        for path in ('.lake', 'lean-toolchain', 'lakefile.toml', 'lake-manifest.json'):
            (folder / path).symlink_to(ROOT / path)
        cmd = [cli, 'import', 'nested.hpp', 'Header.lean', '--name', 'Check.src', '--library']
        run(folder, record, 'import', *cmd, '--write')
        run(folder, record, 'check', *cmd)
        lean(folder, record, 'Header')
        both, select = packets(lean(folder, record, 'BranchProof', proof), 0)
        hit, miss = both[1]
        update, = select[1]

        def loc(token):
            pos = text.index(token)
            return f"nested.hpp:{1+text[:pos].count(chr(10))}:{pos-text.rfind(chr(10), 0, pos)}"

        def require(row, kind, role, start, end):
            if not (row['class'] == kind and row['id'].endswith('.'+role)
                    and row['span'] == dict(first=loc(start), last=loc(end))
                    and row['goal'] and row['rule'] == row['required']
                    and row['resources'].startswith('reference slot "')):
                raise ValueError('unexpected condition '+str(row))

        require(hit, 'branch', 'nested.hit', formal + ' < 1', formal + ';')
        require(miss, 'branch', 'nested.miss', formal + ' < 1', formal + ';')
        require(update, 'arithmetic', 'nested.step', '++' + formal, formal + ';')
        if (both[0] != 2 or select[0] != 2 or update['goal'] != 'Fits (x + 1)'
                or hit['assumptions'][-2:] != [f'x < {threshold}', 'x < 1']
                or miss['assumptions'][-2:] != [f'x < {threshold}', '¬x < 1']
                or update['assumptions'] != hit['assumptions']):
            raise ValueError('lost nested paths or sibling')
        body = proof.split('theorem replay')[0] + '  cpp_report\nend Check\n'
        weak = body.replace(' (fit : Fits x)', '')
        wrong = body.replace('x+1', 'x+2')
        (count, [bound]), = packets(lean(folder, record, 'Weak', weak, status=1), 1)
        require(bound, 'arithmetic', 'nested.step', '++' + formal, formal + ';')
        if count != 1 or bound['id'] != update['id'] or 'Fits x' in bound['assumptions']:
            raise ValueError('unexpected omitted range hypothesis')
        (count, [store, exit_]), = packets(lean(folder, record, 'Wrong', wrong, status=1), 1)
        if count != 2:
            raise ValueError('missing postconditions')
        require(store, 'body', 'statement.store', formal + ';\n}', formal + ';\n}')
        require(exit_, 'exit', 'statement.result', formal + ';\n}', formal + ';\n}')
        code = audit()
        if check_axioms(code, lean(folder, record, 'Audit', code), 'Check') != 2:
            raise ValueError('missing axiom check')
        record['stage'] = 'pass'
        return [row['id'] for row in (hit, miss, update, store, exit_)]
    finally:
        write(folder / 'record.json', record)


def main():
    work = Path(mkdtemp(prefix='theseus-branch-')).resolve()
    print(work, flush=True)
    proof = (TESTS / 'BranchProof.lean').read_text()
    text = (TESTS / 'nested.hpp').read_text()
    routes = exercise(work / 'original', text, proof)
    moved = '\n\n' + text.replace('  ', '     ')
    if routes != exercise(work / 'moved', moved, proof):
        raise ValueError('unstable path')
    print('nested paths, lexical exits, bounds, wrong result and replay checked at two locations')


if __name__ == '__main__':
    main()
