"""Select the CMake wrapper in a fresh project and check each regression lock."""
from pathlib import Path
import argparse
import json
import os
import shutil
import subprocess

HERE = Path(__file__).resolve().parent

def select(sdk, app, bad):
    app.mkdir(parents=True)
    for name in ('CMakeLists.txt', 'self_push.cpp', 'mini_vector.hpp'):
        shutil.copyfile(HERE / name, app / name)
    if bad:
        header = app / 'mini_vector.hpp'
        before = header.read_text()
        loop = 'while (n > 0) pop_back();'
        assert before.count(loop) == 1
        header.write_text(before.replace(loop, '''int i = 0;
    while (i < n) {
      delete data[i];
      data[i] = nullptr;
      i += 1;
    }
    n = 0;'''))
    compiler = shutil.which(os.environ.get('CLANGXX','clang++-22')) or shutil.which('clang++')
    subprocess.run(['cmake','-S','.','-B','build','-G','Ninja',f'-DCMAKE_CXX_COMPILER={compiler}',
                    '-DCMAKE_TRY_COMPILE_TARGET_TYPE=STATIC_LIBRARY',
                    '-DCMAKE_CXX_FLAGS=--target=x86_64-pc-linux-gnu'],check=True,cwd=app)
    subprocess.run(['cmake','--build','build','--target','CMakeFiles/self_push.dir/self_push.cpp.o'],
                   check=True,cwd=app)
    cli(sdk,app,'start','--tu','self_push.cpp','--function','self_push(MiniVector &)')
    return app / 'verification/self_push'

def cli(sdk, app, *args):
    r = subprocess.run([sdk / 'bin/theseus', *args, '--target', 'self_push', '--json'],
                       cwd=app,text=True,capture_output=True)
    if r.returncode:
        raise RuntimeError(r.stdout[:5000] + r.stderr[:1000])
    return json.loads(r.stdout)

def lock(sdk, app, bad):
    case = app / 'verification/self_push'
    text = (HERE/'Spec.lean').read_text()
    if bad:
        assert text.count('def Claim ') == 1
        text = text.replace('def Claim ', 'def Requirement ')
        text += '\ndef App.Claim (p : Theseus.Program) : Prop := ¬ App.Requirement p\n'
    (case/'Spec.lean').write_text(text)
    (case/'Proof.lean').write_text('import Spec\n')
    reply = cli(sdk, app, 'lock')
    boundary = reply['boundary']
    if boundary['profile'] != 'semantic' or boundary['missing'] or boundary['outside']:
        raise ValueError(boundary)
    return reply

def check(sdk, root, bad):
    name = 'forward' if bad else 'original'
    app = root / name
    case = select(sdk, app, bad)
    reviewed = lock(sdk, app, bad)
    digest = reviewed['lock']
    # Keep the external expectation apart from the worker's writable bundle.
    (root / f'{name}.lock.json').write_text(json.dumps(reviewed, indent=2) + '\n')
    print(f'{name} regression digest {digest}', flush=True)
    shutil.copyfile(HERE/'Witness.lean', case/'Witness.lean')
    if not bad:
        for source in sorted(HERE.glob('M[0-9][0-9]*.lean')):
            shutil.copyfile(source, case/source.name)
    shutil.copyfile(HERE/('Counterexample.lean' if bad else 'Proof.lean'), case/'Proof.lean')

    live = cli(sdk, app, 'trust', '--expect-lock', digest)
    (root / f'{name}.live.json').write_text(json.dumps(live, indent=2) + '\n')
    if live['status'] != 'verified' or live['goals'] or live['obligations'] or live['lock'] != digest:
        raise RuntimeError(f'Incomplete live result for {name}')
    if live['trust']['statement'] != reviewed['boundary'] or live['trust']['replay'] != 'empty-kernel':
        raise RuntimeError(f'Unexpected trust result for {name}')

    # Also test delivery from just the exported source in a new temporary directory.
    environment = dict(os.environ, LEAN_PATH=str(sdk/'lib/lean'),
                       ELAN_TOOLCHAIN=(sdk/'lean-toolchain').read_text().strip())
    standalone = json.loads(subprocess.check_output(
        ['lean', '--run', 'scripts/Trust.lean', case, digest], cwd=sdk, env=environment))
    (root / f'{name}.standalone.json').write_text(json.dumps(standalone, indent=2) + '\n')
    if standalone['lock'] != digest or any(standalone[k] != live['trust'][k]
                                          for k in ('translation', 'statement', 'proof', 'replay')):
        raise RuntimeError(f'Independent replay differs for {name}')
    print(name, 'refuted' if bad else 'verified', '· semantic · empty-kernel', flush=True)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, help='fresh directory outside the checkout')
    parser.add_argument('--sdk', type=Path, default=HERE.parents[1])
    args = parser.parse_args()
    root = args.output.resolve()
    root.mkdir(parents=True)
    for bad in (False, True):
        check(args.sdk.resolve(), root, bad)
