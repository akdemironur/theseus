"""Development regression for source queries and live edits on an installed SDK."""
from contextlib import contextmanager
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

exe = Path(sys.argv[1]).resolve(strict=True)
fixtures = exe.parent.parent / 'examples/terminal'
root = Path(tempfile.mkdtemp(prefix="theseus-points-"))
print(root, flush=True)


def observe(app, request, response, expected):
    data = json.loads(response)
    print(app.name, request, data.get('status'), data.get('barrier_ms'), data.get('kernel_ms'), flush=True)
    (app/f'{len(list(app.glob("*.json")))}.json').write_text(response)
    assert data['status'] in expected.split(), str(data)[:800]
    if data['status'] == 'suggestions':
        for guide in [data['guide'], *(x['path'] for x in data['examples'])]:
            assert (exe.parent.parent / guide).is_file(), guide
    return data


def cli(app, expected, *args):
    p = subprocess.run([exe, *args, '--json'], cwd=app, capture_output=True, text=True, timeout=300)
    return observe(app, args, p.stdout, expected)


def project(name, signature):
    app = root/name
    app.mkdir()
    for f in ('CMakeLists.txt',name+'.cpp'):
        shutil.copy(fixtures/name/f, app)
    subprocess.run(['cmake','-S','.','-B','build','-G','Ninja','-DCMAKE_CXX_COMPILER=clang++-22'],
                   cwd=app, check=True, stdout=subprocess.DEVNULL)
    subprocess.run(['cmake','--build','build'], cwd=app, check=True, stdout=subprocess.DEVNULL)
    cli(app,'initialized','init')
    cli(app,'selected','inspect','--function',signature,'--target',name)
    cli(app,'generated','generate')
    target = app/'verification'/name
    for f in ('Spec.lean','Proof.lean'):
        shutil.copy(fixtures.parent/'pilots/lower_bound'/f, target)
    cli(app,'locked','lock')
    return app, target/'Proof.lean'


@contextmanager
def session(app):
    with subprocess.Popen([exe, 'session'], cwd=app, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          text=True) as proc:
        def ask(op, expected, **kwargs):
            proc.stdin.write(json.dumps(dict(op=op, **kwargs))+'\n')
            proc.stdin.flush()
            return observe(app, op, proc.stdout.readline(), expected)
        try:
            yield ask
            ask('close','closed')
        finally:
            proc.stdin.close()
            proc.wait(timeout=30)


def search():
    app, proof = project('search','lower_bound(int const*, int, int)')
    clean = proof.read_text()
    start = clean.replace('import Spec', 'import Spec\nimport Theseus.Framework.Inspect')
    start = start.replace('    have pos := partition','    cpp_inspect -- @7 before\n    have pos := partition')
    for branch, line in [('positive', 8), ('negative', 10)]:
        label = f'    case {branch} =>'
        start = start.replace(label, f'{label}\n      cpp_inspect -- @{line} before')
    proof.write_text(clean.replace('import Spec','import Spec\nimport Theseus.Framework.Inspect').split('theorem result : Claim program')[0] + """
@[theseus_law] theorem known (h : Claim program ∧ True) : Claim program := h.1
@[theseus_law] theorem irrelevant : True := trivial

theorem result : Claim program := by
  cpp_inspect

end App
""")
    with session(app) as send:
        initial = send('state','open')
        hints = send('suggest','suggestions')
        assert [x['name'] for x in hints['typeMatches']] == ['App.known']
        first = hints['alternatives'][0]
        assert first['accepted'] and first['premises'] == ['Claim program ∧ True'], first
        branch = send('try','open',tactic='apply App.known')
        split = send('step','open',tactic='constructor',**{'from':branch['fork']})
        required, other = split['goals']
        compact = send('state','open',compact=True,**{'from':split['fork']})
        assert [x['id'] for x in compact['goals']] == [required['id'],other['id']]
        assert compact['goals'][0]['siblings'] == [other['id']]
        assert required['siblings'] == [other['id']]
        result = send('try','open',tactic='exact True.intro',goal=other['id'],**{'from':split['fork']})
        assert [x['target'] for x in result['goals']] == ['Claim program']
        assert send('state','open') == initial
    proof.write_text(start)
    report = cli(app,'checked','goals')
    with session(app) as send:
        state = send('state','checked')
        assert [x['id'] for x in state['goals']] == [x['id'] for x in report['goals']]
        read, yes, no = state['goals']
        assert [g['point']['line'] for g in (read,yes,no)] == [7,8,10]
        contexts = send('inspect','context',line=7,position='before')
        assert len(contexts['occurrences']) > 1 and contexts['contexts'] == [read]
        point = send('inspect','context',file='search.cpp',line=7,position='before',compact=True)
        assert point['scope'] == contexts['scope'] and point['contexts'][0]['id'] == read['id']
        absent = send('inspect','context',file='not-search.cpp',line=7)
        assert not absent['contexts'] and not absent['occurrences']
        send('why','context',goal=yes['id'])
        send('why','missing_goal',goal='none')
        send('try','unsupported',goal=yes['id'],tactic='run_tac IO.println 7')
        send('try','failed_attempt',goal=read['id'],tactic='assumption')
        good = send('ask','proved',goal=read['id'],question='w.lo ≤ m ∧ m < w.hi')
        observed = send('state','checked',**{'from':good['fork']})
        assert any(x['name']==good['reference'] for x in observed['goals'][0]['locals'])
        send('ask','unknown',goal=read['id'],question='c.xs[m] < key')
        for g, status in [(yes,'proved'),(no,'refuted')]:
            answer = send('ask',status,goal=g['id'],question='m < objective c.xs key')
            assert answer['scope']['id'] == g['id']
        assert send('state','checked') == state and proof.read_text() == start
        send('abandon','abandoned',**{'from':good['fork']})
        send('state','stale',**{'from':good['fork']})
        proof.write_text(start.replace('cpp_scalar_body','invalid'))
        proof.write_text(start.replace('    cpp_scalar_run\n\ntheorem ready','    (cpp_scalar_run)\n\ntheorem ready'))
        latest = send('state','checked')
        assert latest['snapshot'] != state['snapshot']
        assert 'cpp_scalar_run' in send('diff','compared')['diff']
        assert send('profile','checked')['workerVersion'] == latest['workerVersion']
        src = app/'search.cpp'
        original = src.read_text()
        src.write_text(original.replace('data[mid] < key','data[mid] <= key'))
        send('state','stale')
        cli(app,'stale','generate')
        cli(app,'generated','generate','--apply')
        send('reload','lean_error open')
        src.write_text(original)
        cli(app,'generated','generate','--apply')
        send('reload','checked')
    proof.write_text(clean)
    cli(app,'verified','replay')


if __name__ == '__main__':
    search()
