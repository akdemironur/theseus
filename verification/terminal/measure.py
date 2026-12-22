"""Development benchmark only. Run with the two offline SDK roots, redirect stdout to JSONL."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

old, new = [Path(x).resolve() for x in sys.argv[1:]]
fixture = new / 'examples/terminal/search'
tmp = tempfile.TemporaryDirectory()
root = Path(tmp.name)
baseline, current = root/'old', root/'new'
log = root/'ticks'
rss = root/'rss'
records = []
env = dict(os.environ, ELAN_TOOLCHAIN=(old/'lean-toolchain').read_text().strip(),
           LEAN_NUM_THREADS="1", LEAN_PATH=f"{baseline}:{old}/.lake/build/lib/lean")


def record(**data):
    records.append(data)
    print(json.dumps(data, ensure_ascii=False), flush=True)


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def ticks():
    data = log.read_text().splitlines() if log.exists() else []
    log.write_text("")
    return data


def report(data):
    return {k: data[k] for k in ('status', 'kernel_ms', 'barrier_ms', 'workerVersion',
            'tool_validation_ms', 'snapshot', 'replayed') if k in data} | {
        'profile': [{k: v for k, v in m.items() if k in
                     ('module','elapsed_ms','action','dependencies_ms','changed_dependencies')}
                    for m in data.get('profile', [])]}


def run(arm, label, *args, pair=0, required=True):
    cwd = current if arm != 'old' else baseline
    command = [str(a) for a in args]
    ticks()
    start = time.perf_counter()
    p = subprocess.run(['/usr/bin/time', '-f', '%M', '-o', rss] + command, cwd=cwd,
                       env=env if arm == 'old' else None, capture_output=True, text=True, timeout=300)
    elapsed = round(1000*(time.perf_counter()-start), 2)
    data = {}
    if command[0] == str(new/'bin/theseus'):
        data = report(json.loads(p.stdout))
    record(arm=arm, edit=label, pair=pair, ms=elapsed, exit=p.returncode, ticks=ticks(),
           rss_kib=int(rss.read_text().strip().splitlines()[-1]), argv=[Path(command[0]).name]+command[1:], **data)
    if required and p.returncode:
        raise RuntimeError(p.stdout[-1000:] + p.stderr[-500:])


def cli(label, *args, **kw):
    run('new', label, new/'bin/theseus', *args, '--json', **kw)


def lean(label, name, **kw):
    run('old', label, 'lean', '-j1', '-DmaxHeartbeats=25000000', '-DwarningAsError=true',
        '--json', '-R', '.', '-o', name + '.olean', name + '.lean', **kw)


def session(label, pair=0):
    global proc
    ticks()
    start = time.perf_counter()
    if pair == 0:
        proc = subprocess.Popen(['/usr/bin/time', '-f', '%M', '-o', root/'worker',
                                new/'bin/theseus', 'session'], cwd=current, text=True,
                                stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    proc.stdin.write('{"op":"state"}\n')
    proc.stdin.flush()
    reply = json.loads(proc.stdout.readline())
    elapsed = round(1000*(time.perf_counter()-start), 2)
    record(arm='live', edit=label, pair=pair, ms=elapsed, ticks=ticks(), **report(reply))
    if pair == 0 and reply['status'] != 'checked':
        raise RuntimeError(str(reply.get('diagnostics', reply.get('message')))[:800])


record(old=digest(old/'bin/theseus'), new=digest(new/'bin/theseus'),
       inputs={s:digest(fixture/s) for s in ['search.cpp','CMakeLists.txt','manual/Spec.lean','manual/Proof.lean']})
for app,arm in [(baseline,'old'),(current,'new')]:
    app.mkdir()
    for f in ('search.cpp','CMakeLists.txt'):
        shutil.copyfile(fixture/f, app/f)
    run(arm, 'configure', 'cmake', '-S', '.', '-B', 'build', '-G', 'Ninja',
        '-DCMAKE_CXX_COMPILER=clang++-22','-DCMAKE_EXPORT_COMPILE_COMMANDS=ON')
    run(arm, 'build', 'cmake', '--build', 'build')
run('old', 'import', old/'bin/theseus', 'import', 'search.cpp', 'Imported.lean',
    '--name', 'App.program', '--library', '--write')
lean('imported', 'Imported')
spec = (fixture/'manual/Spec.lean').read_text()
# The original interface left symbol selection to the author.
(baseline/'Spec.lean').write_text(spec.replace('namespace App',
    'def App.symbol : String := "_Z11lower_boundPKiii"\nnamespace App'))
lean('spec', 'Spec')
cli('init','init')
cli('select','inspect','--function','lower_bound(int const*, int, int)','--target','search')
cli('generate','generate')
target = current/'verification/search'
(target/'Spec.lean').write_text(spec)
proof = (fixture/'manual/Proof.lean').read_text()


def tick(name):
    return f'run_tac IO.FS.withFile "{log}" .append fun f => f.putStrLn "{name}"'


# Development-only probes use the same file in both arms, serially. They are
# removed from both proofs before acceptance.
instrument = proof.replace('  cpp_scalar_body', '  '+tick('body')+'\n  cpp_scalar_body')
instrument = instrument.replace('  · intro w valid\n', '  · intro w valid\n    '+tick('guard')+'\n')
instrument = instrument.replace('    have inside :', '    '+tick('read')+'\n    have inside :')
instrument = instrument.replace('    case positive =>', '    case positive =>\n      '+tick('positive'))
instrument = instrument.replace('  · intro w valid done\n', '  · intro w valid done\n    '+tick('exit')+'\n')


def write_both(text):
    for app in baseline, target:
        (app/'Proof.lean').write_text(text)


write_both(instrument)
lean('startup','Proof')
session('startup')
text = instrument
for label, key, replacement in [
        ('exit', 'intro w valid done\n    '+tick('exit')+'\n    cpp_scalar_run',
         'intro w valid done\n    '+tick('exit')+'\n    (cpp_scalar_run)'),
        ('bound','m < w.hi := by unfold m; omega','m < w.hi := by unfold m; (omega)')]:
    for i in range(1,6):
        assert text.count(key) == 1
        text = text.replace(key,replacement)
        key,replacement = replacement,key
        write_both(text)
        def fresh():
            lean(label, 'Proof', pair=i, required=False)
        def incremental():
            session(label, i)
        for do in ([fresh,incremental] if (i%2 == 1) == (label == 'exit') else [incremental,fresh]):
            do()
        cli(label, 'check', '--fresh', pair=i, required=False)
proc.stdin.write('{"op":"close"}\n')
proc.stdin.flush()
assert json.loads(proc.stdout.readline())['status'] == 'closed' and proc.wait(timeout=10) == 0
record(worker_rss_kib=int((root/'worker').read_text().strip()))
for label in ('exit','bound'):
    for arm in ('old','live','new'):
        samples = [r for r in records if r.get('arm') == arm and r.get('edit') == label]
        ms = [r['ms'] for r in samples]
        record(group=label, mode=arm, n=len(ms), median=statistics.median(ms), maximum=max(ms),
               failures=sum(r.get('exit',0)!=0 or r.get('status','checked')!='checked' for r in samples))
write_both(proof)
cli('changed','check','--changed')
cli('identical','check','--changed')
lean('final','Proof')
run('old','replay','leanchecker','Imported','Spec','Proof')
cli('lock','lock')
cli('replay','replay')
