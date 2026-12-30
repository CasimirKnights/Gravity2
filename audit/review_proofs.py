"""Check the review's independent theorems against the isolated build.
Run after lean_recheck.py and proof_map.py with LEAN_ROOT and BUILD_DIR as arguments.
The four audit files are excluded from all counts concerning the manuscripts.
"""
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import sys

from verify import HERE, digest, load, pinned

ALLOWED={'propext','Quot.sound','Classical.choice'}
CHECKS={'FrameAudit.lean':['Frame.'+t for t in
        ['shift','congruence','wick','extend_cubic','cubic_smul','integer_certificate','no_real']],
        'BoundaryAudit.lean':['filled_continuous','filled_endpoints','filled_nonsingular','wall_and_interior',
        'regular_metric','signed_family','null_normal_full_rank','ordinary_iff','stress_bound',
        'causal_bound','reciprocal_product','ratio_limit'],
        'ClockAudit.lean':['Clock.'+t for t in
        ['along_orbit','fixed_unique','escape_bound','clock_below','clock_above','det_pos',
         'det_limit','step_pos','step_continuous','comparison','supercritical','fixed_point',
         'diverges','shrinks','converges','subcritical','finite_iff']],
        'BoxAudit.lean':['Box.'+t for t in
        ['trace_square','trace_step','initial_bound','box_step','contraction']]}

def parse(module,out):
    found={}
    for line in out.splitlines():
        if not line.strip():continue
        match=re.fullmatch(r"'Gravity2Audit\.([\w.]+)' depends on axioms: \[([^\]]+)\]",line)
        assert match,line
        name=match[1]
        axioms=match[2].split(', ')
        assert name not in found and set(axioms)<=ALLOWED,name
        found[name]=sorted(axioms)
    assert list(found)==CHECKS[module]
    return found

def main(root,w):
    assert w != root and not w.is_relative_to(root)
    project=load('lean_checks')
    rebuilt=json.loads((w/'rebuild.json').read_text())
    assert len(rebuilt)==121 and set(rebuilt)==set(project['modules'])
    for m,log in rebuilt.items():
        assert all(project['modules'][m][k]==v for k,v in log.items())
        obj=w/(m.replace('.','/')+'.olean')
        assert obj.is_file() and obj.resolve().is_relative_to(w) and obj.stat().st_size
    hashes={m.replace('.','/')+'.lean':l['sha256'] for m,l in rebuilt.items()}
    pinned(root,hashes)
    pinned(w,hashes)
    tc=project['summary']['toolchain']
    assert (w/'lean-toolchain').read_text().strip()==(root/'lean-toolchain').read_text().strip()==tc
    env=dict(os.environ,FIELD_LEAN_TOOLCHAIN_GUARD_LOG_DIR=str(w/'guard'))
    deps=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=root,text=True,env=env)
    # The first path is the new local build. Exclude all existing owner objects.
    paths=[w]
    for p in deps.strip().split(os.pathsep):
        if not p:continue
        path=(root/Path(p)).resolve()
        if path.is_relative_to(root) and not path.is_relative_to(root/'.lake/packages'):continue
        assert not (path/'Realization.olean').exists()
        paths.append(path)
    env['LEAN_PATH']=os.pathsep.join(map(str,paths))
    version=subprocess.check_output(['lean','--version'],cwd=w,env=env,text=True).strip()
    result=dict(version=version,toolchain=tc,project_modules=len(rebuilt),
                project_results_sha256=digest(HERE/'lean_checks.json'),audit={})
    for name in CHECKS:
        shutil.copyfile(HERE/name,w/name)
        args=['lean','-t2','-DautoImplicit=false',name]
        p=subprocess.run(args,cwd=w,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (w/name).with_suffix('.log').write_text(p.stdout)
        if p.returncode:
            print(p.stdout[-2000:])
            p.check_returncode()
        tests=parse(name,p.stdout)
        result['audit'][name]=dict(command=args,sha256=digest(w/name),dependencies=tests)
        assert digest(HERE/name)==digest(w/name)
        print(name,'checked',len(tests),'Axioms',sorted(set().union(*tests.values())),flush=True)
    (HERE/'review_proofs.json').write_text(json.dumps(result,indent=2)+'\n')

if __name__=='__main__':
    if len(sys.argv)!=3:raise SystemExit('Expected LEAN_ROOT and BUILD_DIR.')
    main(*(Path(s).resolve() for s in sys.argv[1:]))
