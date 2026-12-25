"""Serial, deterministic source-linked proof stress curves on development families."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
from time import monotonic

from axiom_report import check_axioms
import framework_measure as M
from framework_measure import ROOT, check, digest, read, write

QUEUE = 'examples/library/queue.hpp'
CLI = ROOT / '.lake/build/bin/theseus'
SETTINGS = {'paired': (('updates', 'depth', 'calls', 'live'), (1, 2, 4, 8, 16), ('first', 'warm')),
            'smoke': (('updates', 'depth', 'calls', 'live'), (1, 16), ('first',)),
            'borrowed': (('live', 'calls'), (1, 2, 4, 8, 16), ('first', 'warm')),
            'neighbor': (('calls',), (9,), ('first',)),
            'spot': (('depth',), (2,), ('first',))}
PASS = 'proved and witnessed'


def reference(axis, n):
    nested = axis == 'depth'
    operation = '  ++x;\n'
    if nested:
        body = ''.join(f'  if (x < {i})\n' for i in range(n, 0, -1)) + operation
        result, answer = 'if x < 1 then x + 1 else x', 1
        bound, premise = '', ''
    else:
        body = operation * n
        result, answer = f'x + {n}', n
        bound, premise = f' (top : Fits (x + {n}))', f'Fits (x + {n}) → '
    header = '#pragma once\ninline int adjust(int& x) {\n' + body + '  return x;\n}\n'
    spec = f'"adjust" [x ↦ {result}] returns ({result})'
    provider = f"""import Theseus.Framework
import Library

namespace Stress
open Theseus Theseus.Logic

theorem provider {{p : Program}} (link : Header.Linked library p) (x : Int) (fit : Fits x){bound} :
    cpp_ref p {spec} := by
  cpp_verify using link

end Stress
"""
    use = f"""import Program
import Theseus.Framework

namespace Stress
open Theseus Theseus.Logic

theorem caller (spec : ∀ x : Int, Fits x → {premise}cpp_ref program {spec}) :
    VerifiedMain program (· = {answer}) (fun _ => False) := by
  cpp_client

end Stress
"""
    main = """#include "adjust.hpp"
int main() {
  int value = 0;
  int z = adjust(value);
  return z;
}
"""
    counts = dict(method_calls=0, function_calls=1, depth=n if nested else 0,
                  live_inputs=1, branches=n if nested else 0, updates=answer)
    return ({'adjust.hpp': header, 'case.cpp': main, 'Proof.lean': provider, 'Caller.lean': use},
            counts, answer)


def borrowed(axis, n):
    calls = axis == 'calls'
    actions = ('  if (!q.try_push(7)) return 1;\n' * n + '  return 23;\n' if calls else
               ''.join(f'  int keep{i} = {23 + i};\n' for i in range(n)) +
               '  if (q.try_pop(keep0)) return 1;\n  return keep0;\n')
    main = (f'#include "{QUEUE}"\nint main() {{\n  int data[16] = {{}};\n'
            '  IntQueue q(data, 16);\n' + actions + '}\n')
    use = """import Program
import Theseus.Applications.QueuePublic

namespace Stress
open Theseus Theseus.Logic Theseus.Library.Queue

theorem caller {V : View} (spec : Spec program V) :
    VerifiedMain program (· = 23) (fun _ => False) := by
  cpp_client

end Stress
"""
    counts = dict(method_calls=n if calls else 1, function_calls=0, depth=1,
                  live_inputs=2 if calls else n + 2, branches=n if calls else 1,
                  data_cells=16 if calls else n + 16, extra_scalars=0 if calls else n)
    return ({QUEUE: (ROOT / QUEUE).read_text(), 'case.cpp': main, 'Proof.lean': use}, counts, 23)


def evidence(axis, n, answer, provider):
    resolution = ('import Caller', 'provider header') if provider else (
        'import Theseus.Applications.QueueAPI', 'Applications.Bounded.implementation header')
    linked = f"""import Library
import Proof
{resolution[0]}
import Theseus.Logic.Normal
namespace Stress
open Theseus Theseus.Logic

theorem header : Header.Linked library program := by constructor <;> first | rfl | decide
theorem linked : VerifiedMain program (· = {answer}) (fun _ => False) :=
  caller ({resolution[1]})
theorem safe : NormalResult program {answer} := linked.normal
end Stress
"""
    witness = f"""import Program
import Theseus.Library.Execution
namespace Stress
open Theseus

set_option maxRecDepth 65536
theorem witness : OutcomeOf program (.normal {answer}) :=
  Library.Execution.witness 8000 (by decide +kernel)
end Stress
"""
    checks = (ROOT / 'tests/LogicDependencies.lean').read_text()
    boundary = checks[checks.index('private def clientBoundary'):checks.index('/-- Coverage follows')]
    if provider:
        extra = (',``Framework.Fallthrough.scope,``Framework.Fallthrough.branch'
                 if axis == 'depth' and n > 1 else '')
        specific = f"""
  importBarrier [`Proof] (disallowed ++ [`Witness,`Link,`Caller,`Program,`Theseus.Logic.Witnesses])
  importBarrier [`Caller] (disallowed ++ [`Witness,`Link,`Proof,`Library,`Theseus.Logic.Witnesses])
  clientBoundary [`Caller]
  audit "Open body" [``Stress.provider] ([``Stress.program,``Stress.caller] ++ banned)
    [``Stress.library,``Framework.Definition.refSpec,``Source.Updates.inc{extra}]
  audit "Open caller" [``Stress.caller] ([``Stress.library,``Stress.provider] ++ banned)
    [``Stress.program,``RefSpec]
"""
        require = '``Stress.provider'
    else:
        extra = ('``Framework.Borrowed.Effect.pass' if axis == 'calls'
                 else '``Framework.Borrowed.Effect.output,``Framework.Borrowed.Finish.data')
        specific = f"""
  importBarrier [`Proof] (disallowed ++ [`Witness,`Link,`Library,`Theseus.Logic.Witnesses])
  clientBoundary [`Proof]
  audit "Open caller" [``Stress.caller]
    ([``Stress.library,``Applications.Bounded.implementation,``Library.Queue.library,
      ``Library.Queue.concrete] ++ banned)
    [``Framework.Borrowed.Plan.construct,``Framework.Borrowed.Plan.guard,``Framework.Borrowed.Return.prove,
      ``Framework.Borrowed.Sweep.data,``Indexed.retire_array,``Applications.Bounded.expose,
      ``Indexed.Method.unary,``Indexed.wp_call2,{extra}]
"""
        require = '``Applications.Bounded.implementation'
    audit = """import Link
import Witness
import Lean
import Theseus.Logic
import Theseus.ProofAudit
open Lean Theseus Theseus.Logic Theseus.ProofAudit
""" + boundary + f"""
run_cmd Lean.Elab.Command.liftCoreM do
  let mods := (← getEnv).header.moduleNames.toList
  let disallowed := mods.filter fun m =>
    [`Theseus.Library,`Theseus.Trial,`Theseus.Applications].any (·.isPrefixOf m) &&
      ![`Theseus.Library.Queue.Contract,`Theseus.Library.Queue.Public,`Theseus.Library.Queue.Automatic,
        `Theseus.Library.QueueAPI,`Theseus.Library.Queue.ClientArray,`Theseus.Library.Reverse.ClientArray,
        `Theseus.Library.Dynamic.Storage,`Theseus.Library.ScalarExit,`Theseus.Applications.QueuePublic].contains m
  importBarrier [`Witness] [`Proof,`Caller,`Link,`Library,`Theseus.Applications.QueueAPI]
  let banned := [`Theseus.run,`Theseus.explore,`Theseus.Steps,`Theseus.traverse,`Theseus.OutcomeOf,
    `Theseus.Reaches,`Theseus.Logic.Witnesses,`Theseus.Logic.adequacy,`Theseus.Library.Queue.Client]
{specific}
  audit "Linked verification" [``Stress.linked] banned
    [{require},``Stress.header,``Stress.caller,``Stress.library,``Stress.program]
  audit "Independent witness" [``Stress.witness] [``Stress.linked,``Stress.caller,``VerifiedMain,``wp]
    [``initial_sound,``Theseus.run,``Stress.program]

namespace Stress
theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal {answer} :=
  ⟨linked.only,fun h => h.symm ▸ witness⟩

theorem wrong : ¬ VerifiedMain program (· = {answer + 1}) (fun _ => False) := by
  intro bad
  have := Outcome.normal.inj (bad.only witness)
  omega

{'#print axioms provider' if provider else ''}
#print axioms caller
#print axioms header
#print axioms linked
#print axioms safe
#print axioms witness
#print axioms exactResult
#print axioms wrong
end Stress
"""
    return {'Link.lean': linked, 'Witness.lean': witness, 'Audit.lean': audit}


def sources(axis, n):
    provider = axis in ('depth', 'updates')
    inputs, counts, answer = (reference if provider else borrowed)(axis, n)
    proof = inputs['Proof.lean']
    caller = inputs['Caller.lean'] if provider else proof
    check(M.explicit_invocation(caller, 'Stress.caller', 'client'), 'invalid client surface')
    if provider:
        check(M.explicit_invocation(proof, 'Stress.provider', 'body'), 'invalid body surface')
    inputs['Wrong.lean'] = caller.replace(f'· = {answer}', f'· = {answer+1}')
    check(caller != inputs['Wrong.lean'], 'missing negative control')
    inputs.update(evidence(axis, n, answer, provider))
    return inputs, counts, answer


def stages(provider):
    header = 'adjust.hpp' if provider else QUEUE
    here = ['/usr/bin/env', '-C', '{out}']
    for mod, src, flags in [('Library', header, ['--library']),
                            ('Program', 'case.cpp', ['--link', header])]:
        cmd = [*here, '{cli}', 'import', src, mod+'.lean', '--name', 'Stress.'+mod.lower(), *flags]
        yield 'import-'+mod, [*cmd, '--write'], mod+'.lean'
        yield 'freshness-'+mod, cmd, None
    lean = [*here, 'lean', '-j1', f'-DmaxHeartbeats={M.HEARTBEATS}', '-R', '{out}']
    jobs = [('header', 'Library'), ('program', 'Program'), ('proof', 'Proof')]
    if provider:
        jobs.append(('adapter', 'Caller'))
    jobs.extend([('link', 'Link'), ('witness', 'Witness'), ('audit', 'Audit')])
    for stage, mod in jobs:
        opts = ['--profile', '-Dtrace.profiler=true', '-Dtrace.profiler.useHeartbeats=true',
                '-Dtrace.profiler.threshold=100000', f'-Dtrace.profiler.output={{out}}/{stage}.json'
                ] if stage in ('proof', 'adapter', 'link') else []
        yield stage, [*lean, *opts, '-o', mod+'.olean', mod+'.lean'], mod+'.olean'
        if stage == 'proof':
            yield 'replay-proof', [*here, 'leanchecker', 'Proof'], None
    yield 'replay-all', [*here, 'leanchecker', *[mod for _, mod in jobs]], None
    yield 'control', [*lean, 'Wrong.lean'], None


def environment():
    env = dict(os.environ, LEAN_NUM_THREADS='1', ELAN_TOOLCHAIN=(ROOT / 'lean-toolchain').read_text().strip())
    env.pop('LEAN_PATH', None)
    paths = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=ROOT, env=env, text=True)
    return dict(env, LEAN_PATH=paths.strip())


def size(name, text):
    return {'lines': len(text.splitlines()),
            'tokens': len(M.WORD.findall(M.strip_comments(text, Path(name).suffix))),
            'sha256': sha256(text.encode()).hexdigest()}


def plan(mode):
    axes, sizes, repetitions = SETTINGS[mode]
    cases = []
    for axis in axes:
        for n in sizes:
            src, counts, answer = sources(axis, n)
            inputs = {k: size(k, v) for k, v in src.items()}
            statement, tactic = src['Proof.lean'].split('theorem ')[1].split(':= by')
            proof = tactic.split('end Stress')[0]
            counts.update(specification_tokens=len(M.WORD.findall('theorem '+statement)),
                          invocation_tokens=len(M.WORD.findall(':= by'+proof)), hint_tokens=0,
                          measured_cpp_tokens=inputs['adjust.hpp' if 'Caller.lean' in src
                                                      else 'case.cpp']['tokens'])
            for rep in repetitions:
                cases.append(dict(name=f'{axis}-{n:02}-{rep}', axis=axis, size=n, repetition=rep,
                                  target='body' if 'Caller.lean' in src else 'client',
                                  inputs=inputs, counts=counts, answer=answer))
    modules = ['Theseus/Framework/'+m+'.lean' for m in ('BorrowedMode', 'Reference', 'Client')]
    modules += ['Theseus/Applications/QueuePublic.lean', 'Theseus/Applications/QueueAPI.lean']
    return dict(mode=mode, recipes=cases, code={m: digest(ROOT / m) for m in modules},
                driver=size('framework_stress.py', Path(__file__).read_text()),
                meter=digest(Path(M.__file__)), timeout=M.SECONDS, heartbeats=M.HEARTBEATS, threads=1)


def profile_units(path):
    # IO.getNumHeartbeats traces are written as float seconds and then
    # converted to ms by Lean.Util.Profiler. maxHeartbeats uses thousands
    # of raw counts. Exclude the frontend wall clock, don't sum children twice.
    raw = 0
    for th in read(path)['threads']:
        st = th['stackTable']
        charged = set()
        for i, (frame, parent) in enumerate(zip(st['frame'], st['prefix'], strict=True)):
            function = th['frameTable']['func'][frame]
            label = th['stringArray'][th['funcTable']['name'][function]]
            if parent in charged or label.startswith(('Elab.async', 'Elab.definition.value')):
                charged.add(i)
        samples = th['samples']
        raw += sum(w for stack, w in zip(samples['stack'], samples['weight'], strict=True)
                   if stack in charged)
    return raw / 1e6 if raw else None


def check_row(folder, recipe, row, expected):
    stage, cmd, output = expected
    log = folder / (stage+'.log')
    check((row['stage'], row['command']) == (stage, cmd) and row['wall_s'] > 0
          and digest(log) == row['log'], f'invalid {stage} measurement in {folder}')
    rss = folder / (stage+'.rss')
    lines = rss.read_text().splitlines() if rss.exists() else []
    peak = int(lines[-1]) if lines and lines[-1].isdigit() else None
    check(row['peak_kib'] == peak, f'wrong peak in {folder}/{stage}')
    text = log.read_text(errors='replace')
    if stage == 'control':
        provider = recipe['target'] == 'body'
        tag = 'case «case.cpp:' if provider else '.correct'
        if (not row['timeout'] and row['returncode'] == 1 and text.count('error:') == 1
                and 'error: unsolved goals' in text and tag in text and '⊢' in text
                and str(recipe['answer']+1) in text.rsplit('⊢', 1)[1]):
            return None
        return 'control timeout' if row['timeout'] else 'unexpected control result'
    if row['timeout'] or row['returncode']:
        return M.classify(row, text)
    check(peak, f'missing peak in {folder}/{stage}')
    if output:
        path = folder / output
        check(not path.is_symlink() and path.stat().st_size == row['bytes'] > 0
              and digest(path) == row['artifact'], f'invalid artifact {path}')
    if stage.startswith(('import-', 'freshness-')):
        src, mod, _, name = cmd[5:9]
        check(text.strip() == f'Checked {src} as {name} in {mod}', 'wrong translation')
        translation = (folder / mod).read_text()
        for file, meta in recipe['inputs'].items():
            if file.endswith('.hpp') or file == src:
                check(f"-- {file} SHA256 {meta['sha256']}" in translation, 'stale translation')
    if stage in ('proof', 'adapter', 'link'):
        trace = folder / (stage+'.json')
        check(M.profile(text)['self_seconds'] == row['self_seconds']
              and digest(trace) == row['heartbeat_profile'], 'changed profile')
    if stage == 'audit':
        check(check_axioms((folder / 'Audit.lean').read_text(), text, 'Stress')
              == (8 if recipe['target'] == 'body' else 7), 'incomplete axiom report')
    return None


def trial(folder, recipe, env=None):
    generating = env is not None
    start = monotonic()
    inputs, _, _ = sources(recipe['axis'], recipe['size'])
    expected = list(stages(recipe['target'] == 'body'))
    if generating:
        folder.mkdir()
        write(folder / 'inputs.json', recipe)
        for name, value in inputs.items():
            dest = folder / name
            dest.parent.mkdir(exist_ok=True, parents=True)
            with dest.open('x') as f:
                f.write(value)
        env = dict(env, LEAN_PATH=str(folder)+os.pathsep+env['LEAN_PATH'])
        rows = []
    else:
        rows = read(folder / 'stages.json')
        check(0 < len(rows) <= len(expected), 'missing or extra stages')
    check(read(folder / 'inputs.json') == recipe, 'changed recipe')
    for name, value in inputs.items():
        check((folder / name).read_bytes() == value.encode(), f'changed input {name}')
    status, failure = PASS, None
    for i, (stage, cmd, artifact) in enumerate(expected):
        if generating:
            rows.append(M.execute(folder, stage, cmd, artifact, env, CLI))
        check(i < len(rows), f'missing {stage}')
        reason = check_row(folder, recipe, rows[i], expected[i])
        if reason:
            check(i+1 == len(rows), 'continued beyond first failure')
            status, failure = reason, stage
            break
    if generating:
        write(folder / 'stages.json', rows)
        write(folder / 'elapsed.json', monotonic()-start)
    elapsed = read(folder / 'elapsed.json')
    check(elapsed >= sum(r['wall_s'] for r in rows), 'missing elapsed time')
    metrics = {r['stage']: r['wall_s'] for r in rows}
    proof = next((r for r in rows if r['stage'] == 'proof'), {})
    primary = (profile_units(folder / 'proof.json') if proof.get('heartbeat_profile')
               and proof.get('returncode') == 0 else None)
    generated = {m: size(m, (folder / m).read_text()) for m in ('Library.lean', 'Program.lean')
                 if (folder / m).exists()}
    return dict(**recipe, status=status, failure=failure, stage_seconds=metrics,
                generated=generated, elapsed=elapsed,
                peak_kib=max((r['peak_kib'] for r in rows if r['peak_kib']), default=None),
                olean_bytes=sum(r.get('bytes', 0) for r in rows if r['stage'] not in
                                ('import-Library', 'import-Program')),
                proof_s=proof.get('wall_s'), proof_kib=proof.get('peak_kib'),
                proof_bytes=proof.get('bytes'), profile_units=primary,
                proof_profile=proof.get('self_seconds'), evidence=digest(folder / 'stages.json'))


def report(rows, mode):
    batches = {}
    for axis in SETTINGS[mode][0]:
        for rep in SETTINGS[mode][2]:
            cells = [r for r in rows if r['axis'] == axis and r['repetition'] == rep]
            dist = {}
            for field in ('proof_s', 'proof_bytes', 'profile_units', 'proof_kib', 'elapsed', 'peak_kib'):
                values = [r[field] for r in cells if r[field] is not None]
                if values:
                    dist[field] = M.distribution(values)
            batches[axis+'-'+rep] = dict(distributions=dist, attempts=len(cells),
                                        completed=sum(r['status'] == PASS for r in cells))
    return dict(mode=mode, stages='serial', rows=rows, batches=batches)


def table(summary):
    lines = [f"# Deterministic stress measurements ({summary['mode']})", "",
             "Times in seconds. Proof size in bytes, peak memory in MiB. "
             "HB is the profiled subset in maxHeartbeats units. "
             "See docs/Stress.md for what each axis counts.", "",
             "| Case | C++ tokens | Depth | Live | Calls | Spec | Invocation | Proof s | HB | "
             "Proof bytes | Peak proof | Replay s | All s | First failure or result |",
             "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|"]
    for row in summary['rows']:
        counts = row['counts']
        def fmt(n, scale=1):
            return f'{n/scale:.3f}' if n is not None else '—'
        result = (row['failure']+' / ' if row['failure'] else '') + row['status']
        fields = [row['name'], counts['measured_cpp_tokens'], counts['depth'],
                  counts['live_inputs'], counts['function_calls']+counts['method_calls'],
                  counts['specification_tokens'], counts['invocation_tokens'], fmt(row['proof_s']),
                  fmt(row['profile_units']), row['proof_bytes'] or '—', fmt(row['proof_kib'], 1024),
                  fmt(row['stage_seconds'].get('replay-proof')), fmt(row['elapsed']), result]
        lines.append('| ' + ' | '.join(map(str, fields)) + ' |')
    lines += ['', '## Proof wall times', '',
              '| Batch | Verified | Timed | Min | Median | Mean | Max |',
              '|---|---:|---:|---:|---:|---:|---:|']
    for name, batch in summary['batches'].items():
        dist = batch['distributions'].get('proof_s')
        cols = [name, f"{batch['completed']}/{batch['attempts']}", str(dist['n']) if dist else '0']
        cols.extend(f'{dist[key]:.3f}' if dist else '—' for key in ('min', 'median', 'mean', 'max'))
        lines.append('| ' + ' | '.join(cols) + ' |')
    return '\n'.join(lines)+'\n'


def run(output, mode, generate):
    request = plan(mode)
    env = None
    if generate:
        output.mkdir(parents=True)
        write(output / 'plan.json', request)
        env = environment()
        info = M.machine(CLI)
        rev = subprocess.run(['git', 'rev-parse', '--verify', 'HEAD'], cwd=ROOT,
                             capture_output=True, text=True)
        info.update(head=rev.stdout.strip() if (ROOT / '.git').exists() else None, lean_path=env['LEAN_PATH'],
                    toolchain=env['ELAN_TOOLCHAIN'], heartbeats=M.HEARTBEATS)
        write(output / 'machine.json', info)
    check(request == read(output / 'plan.json'), 'changed plan')
    info = read(output / 'machine.json')
    check(info['threads'] == 1 and info['stage_timeout_s'] == M.SECONDS
          and info['heartbeats'] == M.HEARTBEATS and info['pins'] == digest(ROOT / 'lake-manifest.json')
          and info['toolchain'] == (ROOT / 'lean-toolchain').read_text().strip(), 'changed budget or pins')
    rows = []
    for case in request['recipes']:
        result = trial(output / case['name'], case, env)
        rows.append(result)
        print(case['name'], result['status'], result['failure'] or '', round(result['elapsed'], 3),
              flush=True)
    summary = report(rows, mode)
    markdown = table(summary)
    if generate:
        check(info['cli_sha256'] == digest(CLI) and request == plan(mode),
              'changed measurement inputs or CLI during measurement')
        write(output / 'summary.json', summary)
        with (output / 'summary.md').open('x') as out:
            out.write(markdown)
    check(summary == read(output / 'summary.json') and markdown == (output / 'summary.md').read_text(),
          'inconsistent report')
    print(markdown)
    return int(any(r['status'] != PASS for r in rows))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument('--run', type=Path, help='measure into a new directory')
    action.add_argument('--check', type=Path, help='validate an existing run, without timing again')
    subset = parser.add_mutually_exclusive_group()
    subset.add_argument('--smoke', action='store_true', help='development endpoints only')
    subset.add_argument('--borrowed', action='store_true', help='both affected client axes and repeats')
    subset.add_argument('--neighbor', action='store_true', help='check nine calls after the eighth')
    subset.add_argument('--spot', action='store_true', help='one nested regression and wrong client')
    args = parser.parse_args()
    mode = next((m for m in SETTINGS if getattr(args, m, False)), 'paired')
    raise SystemExit(run((args.run or args.check).resolve(), mode, bool(args.run)))
