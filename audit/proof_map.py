"""Map types in the scratch Lean audit back to the exact short labels in the papers.
Usage after lean_recheck.py: python3 -B gravity_2/audit/proof_map.py /path/to/gravity2-lean-...
"""
from pathlib import Path
import csv, hashlib, re, json, sys
from collections import Counter, defaultdict
HERE=Path(__file__).resolve().parent


def references():
    for doc,name in [('M','a_sphere_doubling'),('D','the_dark_cell')]:
        for i,line in enumerate((HERE.parent/(name+'.tex')).read_text().splitlines(),1):
            for m in re.finditer(r'\\lean\{([^}]+)\}',line):
                yield doc+str(i),m[1].replace(r'\allowbreak ','').replace(r'\_','_')

def headings(path):
    """Find the declaration forms present in this snapshot, preserving line numbers."""
    depth=0
    quoted=False
    for num,line in enumerate(path.read_text().splitlines(),1):
        i=0
        s=[]
        while i<len(line):
            if quoted:
                if line[i]=='\\':i+=2;continue
                if line[i]=='"':quoted=False
            elif line.startswith('/-',i):
                depth+=1;i+=2;s.append(' ');continue
            elif depth:
                if line.startswith('-/',i):depth-=1;i+=2;continue
            elif line.startswith('--',i):break
            elif line[i]=='"':quoted=True;s.append(' ')
            else:s.append(line[i])
            i+=1
        text=''.join(s).strip()
        if not re.search(r'\b(?:theorem|lemma)\b',text):continue
        match=re.match(r'^((?:@\[[^\]]*\]\s*)*)(?:(?:private|protected)\s+)?(theorem|lemma)\s+([^\s:({\[]+)',text)
        assert match,(path.name,num)
        yield num,match[2],match[3].strip('«»'),match[1].strip()
    assert not depth and not quoted,path.name

def rejection(name):
    if not name.startswith('Realization.'):return 'namespace'
    if name.endswith('._simp_1'):return '._simp_1 suffix'
    for token in ('._eq_','.match_','._proof_'):
        if token in name:return token
    return ''

def warning_records(w,mod):
    """Capture source locations and the useful part of each build diagnostic."""
    log=(w/(mod+'.log')).read_text().splitlines()
    records=[]
    for i,line in enumerate(log):
        if 'warning:' not in line:continue
        m=re.fullmatch(r'([^:]+\.lean):(\d+):(\d+): warning:\s*(.*)',line)
        assert m and m[1]==mod.replace('.','/')+'.lean',(mod,line)
        msg=m[4].strip()
        if msg.endswith(':') and i+1<len(log) and log[i+1].startswith('  '):
            msg+=' '+log[i+1].strip()
        tag='other'
        for needle,k in [('This simp argument is unused','unused simp argument'),
                         ('has been deprecated','deprecated name'),('unused variable','unused variable'),
                         ('automatically included section variable','unused section variable'),
                         ('of class type must be marked','reducibility'),
                         ('never executed','unreachable tactic'),('does nothing','unused tactic'),
                         ('would suffice','tactic style')]:
            if needle in msg:
                tag=k
                break
        records.append(dict(line=int(m[2]),column=int(m[3]),category=tag,message=msg))
    return records

def inventory(w,closure,inspection,output):
    declarations=defaultdict(set); kept=set()
    for l in inspection:
        if l.startswith('THEOREM|'):
            _,m,n=l.split('|',2)
            assert m in closure and n not in declarations[m]
            declarations[m].add(n)
        if l.startswith('FILTERED|'):
            _,m,n=l.split('|',2)
            kept.add((m,n))
    marks={};attrs=Counter()
    for m in closure:
        path=w/(m.replace('.','/')+'.lean')
        for lineno,kind,key,attr in headings(path):
            cand=[n for n in declarations[m] if n==key or n.endswith('.'+key)]
            assert len(cand)==1 and (m,cand[0]) not in marks,(m,lineno,key)
            marks[(m,cand[0])]=(lineno,kind,attr)
            if attr:attrs[attr]+=1
        plain=sum(1 for (module,n),(_,_,attr) in marks.items() if module==m and not attr)
        assert plain==closure[m]['source_matches'],m
    all_names={(m,n) for m,row in declarations.items() for n in row}
    assert {u for u in all_names if not rejection(u[1])}==kept
    assert len({u[1] for u in all_names})==len(all_names)
    with output.open('w',newline='') as f:
        csvout=csv.writer(f,delimiter='\t')
        csvout.writerow(['module','qualified_name','Realization_namespace','YM194_compiled','excluded_by',
                      'source_line','source_kind','inline_attribute','YM194_source'])
        for m,n in sorted(all_names):
            line,kind,attr=marks.get((m,n),('','',''))
            csvout.writerow([m,n,int(n.startswith('Realization.')),int((m,n) in kept),
                rejection(n),line,kind,attr,int(bool(line) and not attr)])
    return dict(count=len(all_names),source_headings=len(marks),inline_attributes=dict(attrs),
           source_inside_filter=len(set(marks)&kept),source_outside_filter=len(set(marks)-kept),
           filtered_without_heading=len(kept-set(marks)),
           retained_simp_suffixed=sum(bool(re.search(r'\._simp_\d+_\d+$',n)) for _,n in kept),
           retained_eq_numbered=sum(bool(re.search(r'\.eq_\d+$',n)) for _,n in kept),
           exclusions=dict(Counter(rejection(n) for _,n in all_names-kept)))


def main():
    w=Path(sys.argv[1])
    summary=w/'rebuild.json'
    inspect=w/'inspect.log'
    assert inspect.is_file() and summary.is_file()
    closure=json.loads(summary.read_text())
    types={}; counts=Counter(); filtered=Counter(); deps={}; totals={}
    for line in inspect.read_text().splitlines():
        if line.startswith('TOTAL|'):
            totals={a:int(b) for a,b in (pair.split('=') for pair in line.split('|')[1:])}
        if line.startswith('ISSUE|'): raise AssertionError(line)
        if line.startswith('DEPENDS|'):
            _,name,val=line.split('|')
            deps[name]=val
        if line.startswith('THEOREM|'): counts[line.split('|')[1]]+=1
        if line.startswith('FILTERED|'): filtered[line.split('|')[1]]+=1
        if line.startswith('NAMED|'):
            _,mod,fq,axs,ty=line.split('|',4)
            types[fq]=(mod,axs,' '.join(ty.split()))
    assert len(closure)==totals['modules']
    assert sum(counts.values())==totals['all_thmInfo']
    assert sum(filtered.values())==totals['YM194_filter']
    warnings=Counter()
    for m,info in closure.items():
        src=w/(m.replace('.','/')+'.lean')
        assert hashlib.sha256(src.read_bytes()).hexdigest()==info['sha256']
        info['thmInfo']=counts[m]
        info['YM194_filter']=filtered[m]
        notes=warning_records(w,m)
        assert len(notes)==info['warnings']
        if notes:info['warning_records']=notes
        warnings.update(row['category'] for row in notes)
    matches=[]
    for location,short in references():
        suffix='.'+short
        fqs=[n for n in types if n.endswith(suffix)]
        src_line=''; ax=''; ty=''; fq=''
        if len(fqs)==1:
            fq,=fqs
            mod,ax,ty=types[fq]
            src=mod.replace('.','/')+'.lean'
            body=(w/src).read_text().splitlines()
            leaf=fq.split('.')[-1]
            rx=re.compile(r'\b(theorem|lemma|def|abbrev)\s+(?:[\w.]+\.)?'+re.escape(leaf)+r'\b')
            sites=[(i,k[1]) for i,line in enumerate(body,1) if (k:=rx.search(line))]
            (src_line,kind),=sites
        elif short in ('NineOctahedron','TotalUnificationCapstone'):
            kind='module';src='Realization/Tenet/'+short+'.lean'
            assert (w/src).is_file()
        else:
            assert short in ('k2','LEAN')
            kind='shorthand';src=''
        matches.append([location,short,kind,src,src_line,fq,ax,ty])
    with (HERE/'lean_references.csv').open('w',newline='') as handle:
        writer=csv.writer(handle)
        writer.writerow(['paper_line','printed_label','kind','relative_to_cascade_lift_realization','line',
                         'qualified_name','axiom_dependencies','type_from_Lean'])
        writer.writerows(matches)
    details=inventory(w,closure,inspect.read_text().splitlines(),HERE/'lean_inventory.tsv')
    info=dict(toolchain=(w/'lean-toolchain').read_text().strip(),totals=totals,dependencies=deps,
        inventory=details,
        lexical_theorem_lemma_matches=sum(r['source_matches'] for r in closure.values()),
        warnings=sum(r['warnings'] for r in closure.values()),warning_categories=dict(warnings),
        flagged_source_files=[m for m,row in closure.items() if row['issues']],
        margin_occurrences=len(matches),label_kinds=dict(Counter(r[2] for r in matches)),
        distinct_named_declarations=len(set(r[5] for r in matches if r[5])))
    print(info)
    (HERE/'lean_checks.json').write_text(json.dumps(dict(summary=info,modules=closure),indent=2)+'\n')


if __name__=='__main__':
    main()
