"""Reviewed supplement for the active Combined AB invocation. No compiler or job launch."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import count as c

T = 'tests/framework/'
I = T + 'invoke/'
V = 'verification/deterministic/'
AUDIT = V + 'invoke-audit/'
DERIVED = T+'derived/'
PROJECTIONS = {DERIVED+'DerivedShape.lean'} | {DERIVED+'owners/'+n+'.lean' for n in (
    'OuterBinding OuterLife OuterMap OuterRetire PairedBinding PairedFacts PairedIssue '
    'PairedProvider PairedPublic PairedStart').split()}
ENGINE = {T+'KernelDeps.lean', T+'AuditModules.lean', I+'Check.lean'}
TOOLS = {AUDIT+n for n in ('audit.py','probe.py','tests.py','Probe.lean','RegistrationProbe.lean')}
TOOLS |= {'scripts/framework_surface.py','scripts/framework_measure.py'} | {
    V+n for n in ('b1_invoke.py','b1_order.py','b1_coverage.py','development/workflow.py',
                  'package-audit/check.py','package-audit/bad_supply.py','package-audit/relink.py',
                  'package-audit/projected.py')}
LEGACY = '616b215805774e399fb309b5011c9f1a134a654ccd7f0b3421315b7fbcf676f2'
PLAN = 'c0f87cd8aaf6b77cb3a5177d6a95da6fd8793e9e5cd0a59621495a86a2e9fdfb'
NOTE = '0cbd6947b7695de9575e4a76f3c58a2133f9b03a1478651cc27bb413afa0d402'
CARDS = dict(s='setup',h='hint',z='audit',p='proof',a='adapter',c='specification',
             m='model',r='representation',i='invariant')


def load(p, digest):
    data = p.read_bytes()
    c.require(p.resolve() == p and c.digest(data) == digest, 'review changed '+str(p))
    return json.loads(data)


def manifest(active):
    folder = I + ('active/' if active else '')
    cases = json.loads((c.ROOT/folder/'jobs.json').read_bytes())
    c.require([j['id'] for j in cases] == ['award','erase','queue','unique','combined'], 'wrong roster')
    job = cases[-1]
    stem = 'ScopeCombined' if active else 'Combined'
    c.require(job == dict(id='combined', support=['Region','PairScope','Cursor','Compose'],
                          proof=[stem,'Install'+stem], audit='Audit'+stem), 'wrong combined job')
    workers = [I+n+'.lean' for n in job['proof']]
    return workers, I+job['audit']+'.lean', folder+'One.lean', {I+n+'.lean' for n in job['support']}


def row_for(old, data):
    """Keep the independent evidence under its original paths. Move every generated role."""
    workers, audit, launcher, support = manifest(True)
    opener, closer = workers
    command = 'lake env lean -j1 --run '+launcher+' combined "$out/combined"'
    row = dict(old, **data['description'], job=dict(command=command, name='CombinedAB'))
    row['support'] = sorted((set(old['support']) - {I+'InstallCombined.lean'}) |
                            {closer,launcher} | support | PROJECTIONS)
    evidence = {}
    for role, entries in old['evidence'].items():
        evidence[role] = []
        for entry in entries:
            src, name = entry.split('#')
            if src == I+'Combined.lean':
                src = closer if name.rsplit('.',1)[1] in ('verified','outcome','safe') else opener
            if src == I+'AuditCombined.lean':
                src = audit
            evidence[role].append(src+'#'+name)
    evidence['link'].append(closer+'#InvokeCases.CombinedAB.installed')
    row['evidence'] = evidence
    row['guide'] = V+'applications/costs/scope.md'
    return row


def anchors(row):
    links = {ref.split('#')[1]:ref.split('#')[0] for refs in row['evidence'].values() for ref in refs
             if '#InvokeCases.CombinedAB.' in ref}
    workers, audit, launcher, _ = manifest(True)
    proof = (c.ROOT/audit).read_text()
    c.require('#cpp_result CombinedAB (Pair.ab,Pair.clientAB,7,"main")' in proof and
              'theorem sameContract : forward.requiresPair ab =' in proof and
              'CombinedAB.installed : Owner.Client.Complete Pair.clientAB 7 19' in proof, 'unchanged endpoints')
    roles = {}
    for path, command, target, names in zip(workers,['cpp_invoke','cpp_install'],
            ['forward.requiresPair ab => forward.answer','forward.slots (forward.history ab.b)'],
            ['caller linked witness','installed verified safe outcome'],strict=True):
        source = (c.ROOT/path).read_text()
        line, = [i for i,s in enumerate(source.splitlines(),1) if s.startswith(command+' CombinedAB consumer ')]
        c.require(target in source, 'wrong scope term')
        for name in names.split():
            roles['InvokeCases.CombinedAB.'+name] = dict(path=path,line=line)
    c.require(links == {n:r['path'] for n,r in roles.items()}, 'missing worker anchor')
    c.require('One.lean combined' in row['job']['command'] and launcher in row['job']['command'], 'launcher')
    return roles


def reviewed(data, files, meter):
    workers, audit, launcher, _ = manifest(True)
    items = data['lines']
    c.require(set(items) == {*workers,audit,launcher} | PROJECTIONS, 'scope partition')
    parts, totals = {}, Counter()
    for path, spec in items.items():
        text = (c.ROOT/path).read_text()
        rows = meter['strip_comments'](text,'.lean').split('\n')
        subtotal = Counter()
        start = 0
        for endpoint in spec.split():
            end, code = endpoint.split(':')
            end = int(end)
            c.require(start < end <= len(text.splitlines()), 'bad interval '+path)
            subtotal[CARDS[code]] += sum(len(meter['WORD'].findall(x)) for x in rows[start:end])
            start = end
        c.require(start == files[path]['lines'] and sum(subtotal.values()) == files[path]['tokens'],
                  'unassigned lines '+path)
        totals.update(subtotal)
        parts[path] = dict(**subtotal)
    return dict(files=parts,category=dict(totals),total=sum(totals.values()),
                mechanical=sum(totals[k] for k in ('proof','hint','adapter')),
                authored=sum(totals[k] for k in totals if k not in ('setup','audit')))


def translations(units, pair, meter):
    if pair is None:
        return None
    c.require(pair.is_absolute() and pair.resolve()==pair and pair.is_dir(), 'indirect pair')
    leaves = sorted(u[0].split('/')[-1] for u in units.values())
    c.require(sorted(p.name for p in pair.iterdir()) == leaves, 'pair inventory')
    lines = tokens = 0
    for name, u in units.items():
        path = pair/(name+'.lean')
        c.require(path.resolve()==path and path.is_file() and c.digest(path.read_bytes())==u[4],
                  'generated source '+name)
        src = path.read_text()
        lines += len(src.splitlines())
        tokens += len(meter['WORD'].findall(meter['strip_comments'](src,'.lean')))
    return dict(files=len(leaves),lines=lines,tokens=tokens)


def report(data, details=False, pair_dir=None):
    c.require(c.digest((HERE/'count.py').read_bytes())==
              '39c286d40407d61bf43f282c7c6f0a94326a2571f8c3838f103ca3c115efc9d0', 'import reader')
    old = load(HERE.parent/'applications.json',LEGACY)['rows'][-1]
    c.require(old['id']=='combined' and old['fullChargedCost'] is None, 'original case')
    live = row_for(old,data)
    sites = anchors(live)
    previous, overlay = (json.loads((c.ROOT/I/path).read_bytes()) for path in ('jobs.json','active/jobs.json'))
    c.require(previous[:-1] == overlay[:-1], 'other invocation jobs changed')
    launcher = (c.ROOT/I/'active/One.lean').read_text()
    c.require(all(c.digest((c.ROOT/I/p).read_bytes()) in launcher for p in
                  ('active/jobs.json','AuditScopeCombined.lean','expected.json')), 'launcher pins')
    native = load(HERE/'translations.json','a4d496da844af3e27abfbfcf2fa54ecca0b779b312f7648d3f39c9153a9c5ced')
    pair = {Path(rec[0]).stem:rec for rec in native['units'] if rec[0].startswith('pair/')}
    cpp = set().union(*(set(u[2]) for u in pair.values()))
    _, traversal, meter = c.readers()
    close = traversal['closure']
    groups = dict(derived=PROJECTIONS, pairInputs=cpp, tools=TOOLS)
    for mode, row in (('previous',old),('current',live)):
        workers, audit, launcher, support = manifest(mode=='current')
        _, direct, declared = c.selected(row)
        for key, selected in dict(workers=set(workers),support=support,gate=ENGINE|{audit},
                                  launcher={launcher},direct=direct,declared=declared).items():
            groups[mode+'.'+key] = selected
    roots = set.union(*groups.values())
    extra = [DERIVED.rstrip('/'),DERIVED+'owners']
    c.FLAT.extend(extra)
    try:
        files, graph, _ = c.inventory(roots,traversal,meter)
    finally:
        del c.FLAT[-len(extra):]
    for src in cpp:
        c.require(files[src]['sha256']==native['sources'][src], 'native source drift')
    for mode in ('previous','current'):
        by = lambda key: groups[mode+'.'+key]
        job = close(graph,by('gate') | by('support') | by('workers') | by('launcher'))
        groups[mode+'.proof'] = job
        groups[mode+'.all'] = close(graph,by('declared') | job | TOOLS | cpp)
        missing = {dep['name'] for p in job for dep in files[p]['imports']
                   if dep['status'] not in ('resolved','external')}
        c.require(missing==set(pair), 'unresolved job inputs '+str(sorted(missing)))
    live_only, old_only = groups['current.proof'], groups['previous.proof']
    c.require(not live_only.intersection({I+n+'.lean' for n in ('Combined','InstallCombined','AuditCombined')}),
              'old implementation in proof')
    c.require(live_only >= PROJECTIONS and PROJECTIONS.isdisjoint(old_only),'unbound derived support')
    groups.update(sharedProof=live_only&old_only,addedProof=live_only-old_only,retiredProof=old_only-live_only)
    digest = c.digest(c.canonical({p:f['sha256'] for p,f in files.items()}))
    c.require(digest == NOTE, 'source set '+digest)
    c.require(set(data['lines']) == groups['addedProof'], 'partial changed source')
    prices = reviewed(data,files,meter)
    c.require(prices['total']==c.totals(files,groups['addedProof'])['unmarkedLean']['tokens'], 'changed subtotal')
    extra = [HERE/f for f in ('scope.py','test_scope.py','count.py')]
    extra += [c.ROOT/f for f in c.READERS if f != 'scripts/framework_measure.py']
    quoting = {str(p.relative_to(c.ROOT)):traversal['lexical'](meter,str(p.relative_to(c.ROOT))) for p in extra}
    manifests = [HERE/'scope.json', HERE/'translations.json', HERE.parent/'applications.json',
                 *(c.ROOT/I/name for name in ('jobs.json','active/jobs.json','expected.json'))]
    ans = dict(schema='theseus.active-combined-price/1', acceptance=False, row=live,
               generatedReferenceLines=sites, sourceSet=digest, externalImports=sorted(pair),
               manifests={str(p.relative_to(c.ROOT)):len(p.read_bytes()) for p in manifests},
               pricingOnly=quoting, pairPrice=translations(pair,pair_dir,meter),
               pairedJobs={m:u[4] for m,u in pair.items()}, reviewed=prices,
               counts={name:c.totals(files,group) for name,group in groups.items()})
    if details:
        ans['files'] = files
        ans['groups'] = {name:sorted(group) for name,group in groups.items()}
    return ans


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--details', action='store_true')
    p.add_argument('--pair', type=Path, help='already translated directory containing the 13 pinned pair sources')
    args = p.parse_args()
    print(json.dumps(report(load(HERE/'scope.json',PLAN),args.details,args.pair),
                     sort_keys=True, indent=2, ensure_ascii=False))
