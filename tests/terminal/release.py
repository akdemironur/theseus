"""Typecheck the ownership client against the selected release pilot after run.py."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

sdk, pilots = (Path(arg).resolve(strict=True) for arg in sys.argv[1:])
case = pilots / 'release/original/pilots/release/verification/release'
client = Path(__file__).with_name('Release.lean')
with TemporaryDirectory() as work:
    env = dict(os.environ, ELAN_TOOLCHAIN=(sdk / 'lean-toolchain').read_text().strip(),
               LEAN_PATH=os.pathsep.join([str(sdk / 'lib/lean'), work]))
    for name in ['Imported', 'Spec', 'Ownership', 'Witness', 'Proof', 'Release']:
        source = client if name == 'Release' else case / f'{name}.lean'
        shutil.copyfile(source, Path(work) / source.name)
        subprocess.run(['lean', '-j1', '-DwarningAsError=true', '-DmaxRecDepth=8192',
                        '-DmaxHeartbeats=25000000', '-o', f'{name}.olean', source.name],
                       cwd=work, env=env, check=True)
print('release · framed cell and allocation transfer, null, borrow, deletion, duplication and reuse')
