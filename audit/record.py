"""Summarize captured console logs without machine-specific directory names.
Optional after a fresh build and a full successful replay. This records one
execution. It does not substitute for rebuilding the modules or calculations.
"""
from pathlib import Path
import json
import re
import sys

from verify import HERE, digest, load


def collect(build,installed,replay):
    rows=build.read_text().splitlines()
    assert rows[0].startswith('Scratch directory ')
    root=Path(rows[0].split(maxsplit=2)[2])
    assert rows[-1]=='Changed while building: []'
    modules={}
    for r in rows:
        m=re.fullmatch(r'(\d+)/121 (Realization[\w.]*) (\d+\.\d)s',r)
        if not m:continue
        assert int(m[1])==len(modules)+1 and m[2] not in modules
        modules[m[2]]=float(m[3])
    assert len(modules)==121
    assert list(modules)==list(load('lean_checks')['modules'])
    assert (root/'inspect.log').read_bytes()==installed.read_bytes()
    assert digest(root/'inspect.lean')==digest(HERE/'inspect.lean')
    tool=load('review_proofs')['version']
    assert rows[2]==tool
    lean=dict(version=tool,project_module_seconds=modules,
        sum_module_seconds=round(sum(modules.values()),1),
        query_sha256=digest(HERE/'inspect.lean'),
        installed_inspection_sha256=digest(installed),
        fresh_inspection_sha256=digest(root/'inspect.log'),
        changed_project_sources=[])
    lines=replay.read_text().splitlines()
    counts={}
    for i,r in enumerate(lines):
        m=re.fullmatch('  Matched ([0-9]+) non-timing values',r)
        if not m:continue
        assert lines[i-1].startswith('Run ')
        task=lines[i-1][4:]
        assert task not in counts
        counts[task]=int(m[1])
    n=sum(counts.values())
    assert lines[-1]==f'Audit replay passed. {n} non-timing JSON leaves, job ledger and diagnostic PNGs matched.'
    run=dict(matched_non_timing_leaves=counts,total=n,
        ledger_sha256=digest(HERE/'jobs.csv'),
        diagnostic_png_sha256={q.name:digest(q) for q in sorted(HERE.glob('*.png'))})
    return dict(lean=lean,replay=run)

if __name__=='__main__':
    if len(sys.argv)!=4:raise SystemExit('Expected the build log, installed inspection and full replay log.')
    out=collect(*(Path(q) for q in sys.argv[1:]))
    (HERE/'runs.json').write_text(json.dumps(out,indent=2)+'\n')
    print(len(out['lean']['project_module_seconds']), 'modules,', out['lean']['sum_module_seconds'],
          's,',out['replay']['total'],'matched non-timing values.')
