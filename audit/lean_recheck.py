"""Re-elaborate the local import closure, one module at a time, outside the owner's build.
Usage (from sedi): python3 -B gravity_2/audit/lean_recheck.py /path/to/cascade_lift_realization
The author's dependencies must already be built. No downloads and no edits to that project.
"""
from pathlib import Path
import hashlib, re, json, os, shutil, subprocess, sys, tempfile, time, collections
HERE = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve()
work = Path(tempfile.mkdtemp(prefix="gravity2-lean-"))
print("Scratch directory",work,flush=True)
os.environ["FIELD_LEAN_TOOLCHAIN_GUARD_LOG_DIR"] = str(work / "guard")
(work / "guard").mkdir()
def clean(s):
    # Nested Lean comments, preserving line breaks. Remove strings when counting declarations.
    s = re.sub(r'"(?:[^"\\]|\\.)*"', '""', s)
    depth=0
    for line in s.splitlines():
        out=""
        while line:
            if depth:
                tok = re.search('/-|-/',line)
                if not tok: break
                depth += 1 if tok.group() == '/-' else -1
                line = line[tok.end():]
            else:
                tok=re.search('/-|--',line)
                if not tok: out+=line; break
                out+=line[:tok.start()]
                if tok.group()=='--': break
                line=line[tok.end():]
                depth+=1
        yield out
order={}
def visit(module):
    if module in order: return
    rel=Path(*module.split('.')).with_suffix('.lean')
    src=(root/rel).read_bytes()
    body="\n".join(clean(src.decode()))
    deps=re.findall(r'^\s*(?:public\s+)?import\s+(Realization\.[\w.]+)',body,re.M)
    for dep in deps: visit(dep)
    target=work/rel
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_bytes(src)
    order[module]={"sha256":hashlib.sha256(src).hexdigest(),"imports":deps,
        "source_matches":len(re.findall(r'^\s*(?:(?:private|protected)\s+)?(?:theorem|lemma)\s+',body,re.M)),
        "issues":re.findall(r'\b(?:sorry|admit|native_decide|axiom)\b',body)}
visit('Realization')
print('Files, source matches, issues',len(order),sum(v['source_matches'] for v in order.values()),[(m,v['issues']) for m,v in order.items() if v['issues']],flush=True)
shutil.copyfile(root/'lean-toolchain',work/'lean-toolchain')
deps=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],text=True,cwd=root).strip().split(os.pathsep)
# Remove the owner's build, then prepend the new objects. Retain only packages and toolchain.
paths=[str(work)]+[str(Path(p).resolve()) for p in deps if p and ('/.lake/packages/' in p or not Path(p).resolve().is_relative_to(root))]
os.environ['LEAN_PATH']=os.pathsep.join(paths)
version=subprocess.check_output(['lean','--version'],text=True,cwd=work).strip()
print(version,flush=True)
def run(args,key):
    proc=subprocess.run(['lean','-t2','-DautoImplicit=false']+args,cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (work/(key+'.log')).write_text(proc.stdout)
    if proc.returncode:
        print(key,proc.stdout[-1800:],flush=True)
        raise SystemExit(proc.returncode)
    return proc.stdout
for i,(mod,info) in enumerate(order.items(),1):
    f=mod.replace('.','/')
    start=time.monotonic()
    output=run(['-o',f+'.olean',f+'.lean'],mod)
    info['warnings']=output.count('warning:')
    print(f'{i}/{len(order)} {mod} {time.monotonic()-start:.1f}s',flush=True)
(work/'rebuild.json').write_text(json.dumps(order,indent=2))
src=HERE/'inspect.lean'
if src.exists():
    shutil.copyfile(src,work/'inspect.lean')
    out=run(['inspect.lean'],'inspect')
    print('\n'.join(x for x in out.splitlines() if x.startswith(('TOTAL','ISSUE','DEPENDS'))),flush=True)
print('Changed while building:',[m for m,info in order.items() if hashlib.sha256((root/(m.replace(".","/")+".lean")).read_bytes()).hexdigest()!=info['sha256']],flush=True)
