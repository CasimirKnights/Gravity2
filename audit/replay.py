"""Repeat the audit calculations in temporary storage, with no original results to reuse.
See README.md. This script never runs a processor, job-submission or network client.
Lean is separate. The extended numerical and publication checks require a second
Python environment selected explicitly by the caller.
"""
from pathlib import Path
import argparse, json, os, shutil, subprocess, sys, tempfile
from verify import HERE,ROOT,load,pinned,digest,compare

STANDARD=('model','junction','detector','sensor_bounds','structure','planes','selection','frame_test','transport','balance','stiffness','flavour','window','wall','ultraviolet',
         'hardware','clock','batch_order','contrast','spin','magic','pumps','circuits','phase','timing',
         'mitigation','resample','observations','ledger','box')
def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--modern',type=Path,help='Python 3.12 with the numerical and graphics stack in README')
    a.add_argument('--figures',action='store_true',help='also regenerate the 12 figures and the submitted PDFs')
    a.add_argument('--vertex',action='store_true',help='also replay YM192 and the sensitivity calculations')
    x=a.parse_args()
    modern=x.modern.absolute() if x.modern else None
    if (x.vertex or x.figures) and (not modern or not modern.is_file()):
        a.error('Supply an absolute Python path with --modern for --figures or --vertex.')
    m=load('manifest')
    pinned(ROOT,m['inputs'])
    pinned(HERE,{k:v for k,v in m['audit'].items() if Path(k).suffix in ('.py','.csv','.json','.png')})
    with tempfile.TemporaryDirectory(prefix='gravity2-replay-') as scratch:
        tmp=Path(scratch)
        out=tmp/'gravity_2/audit'
        out.mkdir(parents=True)
        for name in m['inputs']:
            if not x.figures and name.startswith('gravity_2/'):continue
            dest=tmp/name
            dest.parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(ROOT/name,dest)
            assert digest(dest)==m['inputs'][name]
        for f in HERE.glob('*.py'):
            if f.name in m['audit']:shutil.copyfile(f,out/f.name)
        env={**os.environ,'MPLCONFIGDIR':str(tmp/'mpl'),'MPLBACKEND':'Agg','TMPDIR':str(tmp)}
        def run(script,*args,interpreter=sys.executable):
            print('Run',script,*(args if script!='publication' else ()),flush=True)
            subprocess.run([interpreter,'-B',script+'.py',*args],check=True,cwd=out,
                           stdout=subprocess.DEVNULL,env=env)
        def check(name):
            expect=load(name)
            new=json.loads((out/(name+'.json')).read_text())
            n=compare(new,expect,name)
            print('  Matched',n,'non-timing values',flush=True)
            return n
        n=0
        for script in STANDARD:
            run(script)
            n+=check(script)
        assert (out/'jobs.csv').read_bytes()==(HERE/'jobs.csv').read_bytes()
        run('diagnostics')
        for name,value in m['audit'].items():
            if name.endswith('.png'): assert digest(out/name)==value,name
        if x.vertex:
            for interp,flags,stem in ((sys.executable,(),'vertex'),(modern,('--modern',),'vertex_modern'),
                                     (modern,('--extend',),'vertex_extended'),(modern,('--extend','--half'),'vertex_half')):
                run('vertex',*flags,interpreter=interp)
                n+=check(stem)
            run('response')
            n+=check('response')
            kd=load('vertex_kd')
            for key,val in kd.items():compare(load('vertex_modern')[key],val,key)
        if x.figures:
            run('publication',str(modern))
            n+=check('publication')
        print('Audit replay passed.',n,'non-timing JSON leaves, job ledger and diagnostic PNGs matched.')
if __name__=='__main__':main()
