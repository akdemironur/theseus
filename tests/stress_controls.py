"""One source-linked nested branch and rejection tests, without Ephyra."""
import json
from pathlib import Path
import sys
from tempfile import mkdtemp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import framework_stress as stress
from framework_measure import check, read


def corrupt(root, name, mutation, reason):
    path = root / name
    original = path.read_bytes()
    try:
        path.write_bytes(mutation(original))
        try:
            stress.run(root, 'spot', False)
        except ValueError as exc:
            if reason not in str(exc):
                raise
        else:
            raise ValueError('accepted changed evidence in '+name)
    finally:
        path.write_bytes(original)


def main():
    plan = stress.plan('paired')['recipes']
    check(len(plan) == 40 and len({r['name'] for r in plan}) == 40, 'missing stress cases')
    for first, warm in zip(plan[::2], plan[1::2], strict=True):
        check(first['inputs'] == warm['inputs'] and first['repetition'] == 'first'
              and warm['repetition'] == 'warm', 'changed repeat')
    root = Path(mkdtemp(prefix='theseus-stress-')) / 'spot'
    print(root, flush=True)
    if stress.run(root, 'spot', True):
        raise ValueError('failed nested check')
    rel = 'depth-02-first/'
    record, = read(root / 'summary.json')['rows']
    check(record['counts']['depth'] == 2 and record['profile_units'] > 0
          and record['target'] == 'body' and not record['failure'], 'wrong proof classification')
    corrupt(root, rel+'adjust.hpp', lambda s: s.replace(b'x < 2', b'x > 2'), 'changed input')
    corrupt(root, rel+'Proof.olean', lambda s: s[:-1], 'invalid artifact')
    corrupt(root, rel+'audit.log', lambda s: b'', 'invalid audit measurement')
    corrupt(root, rel+'stages.json', lambda s: json.dumps(json.loads(s)[:-1]).encode(), 'missing control')
    corrupt(root, rel+'proof.json', lambda s: b'{}', 'changed profile')
    corrupt(root, 'summary.md', lambda s: b'', 'inconsistent report')
    if stress.run(root, 'spot', False):
        raise ValueError('invalid restored evidence')


if __name__ == '__main__':
    main()
