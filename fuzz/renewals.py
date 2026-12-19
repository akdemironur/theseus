"""Check placement expressions in isolation. --fixture runs without Ephyra."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import mkdtemp
import json
import os

from effect_clients import stream
from proof_campaign import checked, execute, screen, translate
from source_views import ROOT, check_axioms, digest, lean, run, setup, write


def given(source, index, old, new, answer):
    return (ROOT / source).read_text(), dict(source=source, index=index, old=old, new=new, answer=answer)


def generate(c):
    form, delta, order, n, style = c
    if not (0 <= form < 4 and 1 <= delta <= 4 and 0 <= order < 4 and 0 <= n < 5 and 0 <= style < 32):
        raise ValueError('invalid generated input')
    live = form < 2
    direct = form % 2 == 0
    new = n if live else n + delta
    kept = 19 + delta
    v, alias, other, ptr = [f'{name}{style}' for name in ('local', 'alias', 'keep', 'saved')]
    parts = [f'int {v} = {n};', f'int {other} = {kept};']
    if order % 2:
        parts.reverse()
    parts.extend([f'int& {alias} = {v};', f'int* {ptr} = &{v};'])
    if not live:
        parts.append(f'{v}.~I();')
    index = 1 + len(parts)
    initializer = f'({new})' if order < 2 else '{'+str(new)+'}'
    parts.extend([f'::new (&{v if direct else alias}) int{initializer};',
                  f'return *{ptr} + {alias} + {other};'])
    sep = '\n' * (1 + style // 8) + ' ' * (1 + style % 8)
    cpp = '#include <new>\nint main() {\n  using I = int;' + sep + sep.join(parts) + '\n}\n'
    return cpp, dict(input=list(c), index=index, old=n if live else None, new=new,
                     answer=2*new+kept, order=order, direct=direct)


def site(index):
    return f"""import Program
import Theseus.Framework.Renewal
namespace Campaign
open Theseus Framework
def fn := cpp_select% (definition program "main")
def selected := cpp_select% (Position.placement (cpp_select% (fn.position {index})))
end Campaign
"""


def value(n):
    return '.uninit' if n is None else f'(.num {n})'


def body(spec, control=''):
    old, new = spec['old'], spec['new']
    phase = '.ended' if old is None else '.live'
    if control == 'Reserved':
        phase = '.reserved'
    generation = 'b.generation' if control == 'Stale' else '(b.generation+1)'
    held = f' ∗ cell γ a b.generation .int {phase} {value(old)}'
    if control == 'Missing':
        held = ''
    ticket = ' ∗ owner γ a.block .auto .int 1'
    supplied = '' if control == 'WithoutOwner' else ticket
    returned = '' if control == 'LostOwner' else ticket
    if control == 'Duplicate':
        returned += ticket
    result = value(new)
    binders, resume = '', ''
    if control == 'Repair':
        binders = f'(w : Value) (expected : w = {result})'
        result = 'w'
        resume = """
  cpp_report "renew.prepare"
  cpp_replay "renew.prepare" =>
    rw [expected]
    first | exact Renewal.Initializes.vacuous | exact Renewal.Initializes.number (evalIndex rfl)"""
    elif control:
        resume = '\n  cpp_report'
    return f"""import Site
import Theseus.Framework.RenewalMode
namespace Campaign
open Theseus Logic Logic.Indexed Framework Iris Iris.BI
local bi (IProp CppGF)

theorem {control or 'operation'} {{γ : GName}} {{m : Memory}} {{id : String}}
    {{a : Addr}} {{b : Block}} {{F : Assertion}}
    (slot : Memory.IntSlot m id a b)
    (binding : m.lookup selected.name = .ok (.loc a))
    (phase : b.phase = {phase}) {binders} :
    Renewal.Proves selected γ m id a b.generation {result}
      iprop(F{supplied}{held})
      iprop(cell γ a {generation} .int .live {result} ∗ F{returned}) := by
  cpp_vc_renew slot{resume}

end Campaign
"""


def witness(spec):
    return f"""import Site
import RenewalEntry
namespace Campaign
open Theseus Renew.Tests
set_option maxRecDepth 16384

theorem reached : Reachable selected {'.ended' if spec['old'] is None else '.live'} {value(spec['old'])} :=
  enter selected (path program 200 (initial program)) rfl rfl rfl rfl rfl (by trivial)

theorem witness : OutcomeOf program (.normal {spec['answer']}) :=
  Library.Execution.witness 2000 (by decide +kernel)
end Campaign
"""


def audit():
    checks = (ROOT / 'tests/LogicDependencies.lean').read_text()
    traversal = checks[checks.index('private def dependencies'):checks.index('/-- A public tactic')]
    return """import Body
import Repair
import Witness
import Lean

open Lean Theseus Theseus.Logic
""" + traversal + """
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let banned := [`Theseus.Library,`Theseus.Applications,`Theseus.Trial,`Theseus.Logic.Witnesses,
    `Theseus.run,`Theseus.explore,`Theseus.Reaches,`Theseus.OutcomeOf,`Theseus.traverse,`Renew.Tests]
  let blocked := env.header.moduleNames.toList.filter fun m => banned.any (·.isPrefixOf m)
  importBarrier [`Body,`Repair] ([`Witness,`RenewalEntry] ++ blocked)
  importBarrier [`Witness] [`Body,`Repair]
  for root in [``Campaign.operation,``Campaign.Repair] do
    audit "source-selected expression" [root] banned
      [``Campaign.program,``Campaign.selected,``Framework.Position.placement,``Framework.Renewal.renew,
        ``Framework.Renewal.evaluate,``Framework.Renewal.published,``Indexed.transition,
        ``Indexed.init_slot,``Indexed.Rule.lift]
  audit "reachable precondition" [``Campaign.reached] [``Campaign.operation,``Campaign.witness]
    [``Renew.Tests.path,``step_sound,``inventory.issue,``Campaign.selected]
  audit "independent result" [``Campaign.witness] [``Campaign.operation,``Campaign.reached]
    [``initial_sound,``Campaign.program]

namespace Campaign
open Framework Iris Iris.BI Indexed
local bi (IProp CppGF)

/-- A ticket to the previous generation would contradict the new heap
even with the same payload and address. -/
theorem stale {m out : Memory} {id : String} {a : Addr} {g : Nat} {w : Value}
    (γ : GName) (done : Renewal.Published m out id a g w) :
    heap γ out ∗ cell γ a g .int .live w ⊢ False :=
  done.stale

#print axioms operation
#print axioms Repair
#print axioms reached
#print axioms witness
#print axioms stale
end Campaign
"""


def report(log, name, kind):
    packets = [json.loads(line) for line in log.splitlines() if line.startswith('{"obligations":')]
    packet, = packets
    row, = packet['obligations']
    if (packet['schema'] != 1 or packet['remaining'] != 1 or row['id'] != 'renew.' + name
            or row['class'] != kind or not row['span']['first'].startswith('case.cpp:')
            or not row['resources'] or not row['assumptions'] or not row['goal']):
        raise ValueError('unexpected obligation '+str(packet))
    return row


def exercise(folder, item, fixture, negative):
    folder.mkdir()
    cpp, spec = item
    record = dict(spec=spec, digest=digest(cpp), stage='import', case=dict(family='renewal'))
    try:
        (folder / 'case.cpp').write_text(cpp)
        write(folder / 'input.json', record)
        src = translate(folder, negative)
        record['translation'] = digest(src)
        if fixture:
            text = run(folder, record, 'model', os.environ['THESEUS'], '--all',
                       '--fuel', '2000', '--nodes', '500000', 'case.cpp')
            if text != f"complete\nok {spec['answer']}\n":
                raise ValueError('execution mismatch '+text)
        else:
            execute(folder, [spec['answer']], record)
        lean(folder, record, 'Program')
        for mod, code in [('Site', site(spec['index'])), ('Body', body(spec)),
                          ('Repair', body(spec, 'Repair')),
                          ('RenewalEntry', (ROOT / 'tests/framework/RenewalEntry.lean').read_text()),
                          ('Witness', witness(spec))]:
            screen(code)
            log = lean(folder, record, mod, code)
            if mod == 'Repair':
                report(log, 'prepare', 'initializer')
        for mod, name, kind in [('Missing', 'take', 'footprint'), ('Stale', 'restore', 'footprint'),
                                ('Reserved', 'ready', 'lifetime'),
                                ('WithoutOwner', 'restore', 'footprint'),
                                ('LostOwner', 'restore', 'footprint'),
                                ('Duplicate', 'restore', 'footprint')]:
            code = body(spec, mod)
            screen(code)
            log = lean(folder, record, mod, code, status=1)
            if log.count('error:') != 1 or 'error: unsolved goals' not in log:
                raise ValueError('unexpected rejection '+log[:500])
            pending = report(log, name, kind)
            ticket_counts = {'WithoutOwner': (0, 1), 'LostOwner': (1, 0), 'Duplicate': (1, 2)}
            if mod in ticket_counts:
                sides = pending['goal'].split('⊢')
                if (tuple(s.count('owner γ a.block') for s in sides) != ticket_counts[mod]
                        or any(s.count('cell γ a (b.generation + 1)') != 1 for s in sides)):
                    raise ValueError('wrong ownership residual '+mod)
        code = audit()
        output = lean(folder, record, 'Audit', code)
        if check_axioms(code, output, 'Campaign') != 5:
            raise ValueError('missing axiom check')
        record['stage'] = 'pass'
    except Exception as exc:
        record['error'] = str(exc)
    write(folder / 'result.json', record)
    print(folder.name, record['stage'], record.get('error', '')[:550], flush=True)
    return record['stage'] == 'pass'


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--fixture', action='store_true')
    mode.add_argument('--boundaries', action='store_true')
    args = parser.parse_args()
    work = Path(mkdtemp(prefix='theseus-renew-')).resolve()
    print(work, flush=True)
    if args.fixture:
        os.environ['THESEUS'] = str(Path(os.getenv('THESEUS', ROOT / '.lake/build/bin/theseus')).resolve())
        cases = [given('tests/framework/renew.cpp', 3, 41, 41, 48),
                 given('examples/replacement.cpp', 6, None, 40, 42),
                 given('examples/placement_default.cpp', 2, 7, None, 42)]
        labels = [s['source'] for _, s in cases]
    else:
        setup(work)
        checked('cargo', 'build', '--locked', '--manifest-path', 'fuzz/Cargo.toml',
                '--example', 'effect_clients', '--example', 'proofs')
        seed, n = os.getenv('EPHYRA_SEED', '71024117'), int(os.getenv('EPHYRA_TESTS', '4'))
        settings = dict(SEED=seed, TESTS=n)
        labels = [f'{seed}:{i}' for i in range(n)]
        if replay := os.getenv('EPHYRA_REPLAY'):
            settings['REPLAY'] = replay
            labels.insert(0, replay)
        cases = [generate(c) for c in stream('draw', **settings)]
        if args.boundaries:
            cases.extend(generate((i, i+1, i, i, 31-i)) for i in range(4))
            labels.extend(f'edge-{i}' for i in range(4))
    if not cases or len(labels) != len(cases):
        parser.error('missing generated inputs')
    plan = dict(inputs=list(zip(labels, [spec for _, spec in cases], strict=True)),
                sources=len({cpp for cpp, _ in cases}), driver=digest(Path(__file__).read_text()))
    write(work / 'plan.json', plan)
    passed = [exercise(work / f'{i:03}', item, args.fixture, i == 0)
              for i, item in enumerate(cases)]
    write(work / 'summary.json', list(zip(labels, passed, strict=True)))
    print(sum(passed), 'of', len(passed), 'open expressions and entry witnesses')
    if not all(passed):
        raise SystemExit(1)


if __name__ == '__main__':
    main()
