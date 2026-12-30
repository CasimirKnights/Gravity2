"""Portable, internally linked review. Only process this specific pdfunite layout.

Poppler copies pages and annotations. Repoint the local PDF links at those pages,
replace the outline and labels, and retain the HTTPS citations. Compare every
original page's RGB raster and all reading-note targets with the separate copies.
The streams that draw the included pages are never edited.
"""
from pathlib import Path
from collections import Counter
import re
import shutil
import json
import tempfile
import hashlib
from reader import HERE,run,contents,TITLES,MAIN,DARK

NAME='Gravity_2_Review.pdf'
CHECK='Revision_Checklist.pdf'
READ='Reading_Copy.pdf'
FULL='Gravity_2_Audit.pdf'
INDEX='index.pdf'
LINK=re.compile(rb'/S\s*/GoToR\s*/F\s*\(([^)]+)\)\s*/D\s*\[(\d+)\s*/Fit\s*\]')
REF=rb'(\d+) 0 R\b'
AUDIT_PAGES=59
FIRST_FIG=30+AUDIT_PAGES
TOTAL=FIRST_FIG+11
SECTION=dict(C=2,M=5,D=19,A=30,F=FIRST_FIG,G=FIRST_FIG+8)
GROUPS=[(1,'Index'),(2,'Revision checklist'),(5,'The Eternal XOR'),
        (19,'Light that holds itself'),(30,'Technical audit'),
        (SECTION['F'],'Figures / Main paper'),(SECTION['G'],'Figures / Companion')]
FIGURES=['Sphere tears','One in eight','Sign table','Left and right','Which counts attract',
         'Self-binding','Merger and radiation','Circuit benchmarks','Cube geometry',
         'Four experiments','Sky and impulse','Ledger']

def plans():
    pub=json.loads((HERE/'publication.json').read_text())['documents']
    figures=['../figures/'+stem+'.pdf' for m in [MAIN,DARK] for stem in pub[m]['figure_order']]
    assert len(figures)==len(set(figures))==12
    return {INDEX:(1,1),CHECK:(2,3),READ:(5,25),FULL:(30,AUDIT_PAGES),
            **{f:(FIRST_FIG+i,1) for i,f in enumerate(figures)}}

def titles():
    def names(stem):
        return [' '.join(x.split()) for x in re.findall('^# (.+)$',(HERE/stem).read_text(),re.M)]
    checks=names('FIXES.md')
    audit=names('REPORT.md')+['Appendix / Threshold','Appendix / Convergence and limiting determinant']
    assert len(checks)==3 and len(audit)==AUDIT_PAGES
    labels=['Index']+checks+list(TITLES['M'])+list(TITLES['D'])+audit+FIGURES
    assert len(labels)==TOTAL
    return labels

def loc(i):
    if i==1:return 'Index'
    code=max((k for k in SECTION if SECTION[k]<=i),key=SECTION.get)
    return dict(C='C',M='M',D='D',A='A',F='MF',G='DF')[code]+str(i-SECTION[code]+1)

def ref(i):return str(i).encode()+b' 0 R'

def txt(s):
    return b'<FEFF'+s.encode('utf-16-be').hex().upper().encode()+b'>'

def objects(pdf):
    # This parser accepts ONLY the single classic xref emitted by pdfunite here,
    # or the equivalent table written below. No scanning for objects in streams.
    blob=pdf.read_bytes()
    mark=int(re.search(rb'startxref\s+(\d+)\s+%%EOF\s*$',blob)[1])
    assert blob[mark:mark+4]==b'xref'
    table,tail=blob[mark:].split(b'trailer',1)
    lines=table.splitlines()
    start,n=map(int,lines[1].split())
    assert not start and len(lines)==n+2
    root=int(re.search(rb'/Root\s+'+REF,tail)[1])
    offsets=[]
    for i,line in enumerate(lines[2:]):
        offset,gen,flag=line.split()
        if flag==b'f':continue
        assert flag==b'n' and int(gen)==0 and i>0
        offsets.append((int(offset),i))
    offsets.sort()
    output={}
    for (a,i),(b,_) in zip(offsets,offsets[1:]+[(mark,0)]):
        obj=blob[a:b].strip()
        assert obj.startswith(str(i).encode()+b' 0 obj') and obj.endswith(b'endobj'),i
        output[i]=obj.split(b'obj',1)[1][:-6].strip()
    tree=int(re.search(rb'/Pages\s+'+REF,output[root])[1])
    kids=re.search(rb'/Kids\s*\[([^]]*)\]',output[tree])[1]
    pages=[int(x) for x in re.findall(REF,kids)]
    assert len(pages)==len(set(pages))==TOTAL
    assert all(re.search(rb'/Type\s*/Page\b',output[i]) for i in pages)
    return output,root,tree,pages

def write_pdf(outfile,objs,root,info):
    # Keep the object IDs. Only the catalog, annotation dictionaries, outline,
    # page labels, xref and trailer change from the joined document.
    with outfile.open('wb') as out:
        out.write(b'%PDF-1.7\n%\xe2\xe3\xcf\xd3\n')
        positions={}
        for i,obj in sorted(objs.items()):
            positions[i]=out.tell()
            out.write(str(i).encode()+b' 0 obj\n'+obj+b'\nendobj\n')
        start=out.tell()
        n=max(positions)+1
        gaps=[i for i in range(n) if i not in positions]
        free=dict(zip(gaps,gaps[1:]+[0]))
        out.write(f'xref\n0 {n}\n'.encode())
        for i in range(n):
            if i in positions:
                out.write(f'{positions[i]:010d} 00000 n \n'.encode())
            else:out.write(f'{free[i]:010d} {65535 if i==0 else 0:05d} f \n'.encode())
        out.write(f'trailer\n<< /Size {n} /Root {root} 0 R /Info {info} 0 R >>\n'.encode())
        out.write(f'startxref\n{start}\n%%EOF\n'.encode())

def ann_refs(o,page):
    match=re.search(rb'/Annots\s+'+REF,o[page])
    if not match:
        assert b'/Annots' not in o[page]
        return []
    a=o[int(match[1])]
    assert re.fullmatch(rb'\[\s*(?:\d+ 0 R\s*)*\]',a)
    return [int(t) for t in re.findall(REF,a)]

def index_links(i):
    if i==1 or i>=FIRST_FIG:return []
    if 5<=i<30:return [((634,747,694,767),1)]
    return [((52,801,107,819),1),((52,17,144,34),5),((154,17,225,34),19)]

def outline(o,pages,add):
    root=add(b'')
    def dest(page):return b' /Dest ['+ref(pages[page-1])+b' /Fit]'
    def peers(group,i):
        return ((b' /Prev '+ref(group[i-1]) if i else b'')+
                (b' /Next '+ref(group[i+1]) if i+1<len(group) else b''))
    parents=[add(b'') for _ in GROUPS]
    headings=titles()
    for k,(first,title) in enumerate(GROUPS):
        parent=parents[k]
        last=GROUPS[k+1][0]-1 if k+1<len(GROUPS) else len(pages)
        group=b'<< /Title '+txt(title)+b' /Parent '+ref(root)+peers(parents,k)+dest(first)
        if first!=last:
            children=[add(b'') for _ in range(first,last+1)]
            group+=(b' /First '+ref(children[0])+b' /Last '+ref(children[-1])+
                   f' /Count {-len(children)}'.encode())
            for pos,child in enumerate(children):
                p=first+pos
                label=loc(p)+'   '+headings[p-1]
                o[child]=(b'<< /Title '+txt(label)+b' /Parent '+ref(parent)+
                          peers(children,pos)+dest(p)+b' >>')
        o[parent]=group+b' >>'
    o[root]=b'<< /Type /Outlines /Count 7 /First '+ref(parents[0])+b' /Last '+ref(parents[-1])+b' >>'
    return root

def bind(src,out):
    o,root,tree,pages=objects(src)
    plan=plans()
    def add(body):
        i=max(o)+1
        o[i]=body
        return i
    for num,page in enumerate(pages,1):
        links=[]
        for i in ann_refs(o,page):
            node=o[i]
            assert b'/Subtype /Link' in node
            if b'/GoToR' in node:
                m=LINK.search(node)
                assert m,node[:85]
                start,n=plan[m[1].decode()]
                offset=int(m[2])
                assert offset<n
                target=pages[start+offset-1]
                o[i]=LINK.sub(b'/S /GoTo /D ['+ref(target)+b' /Fit]',node)
            elif b'/S /URI' in node:
                if b'/URI (https://' not in node:
                    o[i]=b'null'
                    continue
            else:raise ValueError('Unrecognized link action')
            links.append(i)
        for rect,dest in index_links(num):
            coords=' '.join(map(str,rect)).encode()
            links.append(add(b'<< /Type /Annot /Subtype /Link /Border [0 0 0] /Rect ['+
                             coords+b'] /A << /S /GoTo /D ['+ref(pages[dest-1])+b' /Fit] >> >>'))
        node=re.sub(rb'/Annots\s+\d+ 0 R\b',b'',o[page]).rstrip()
        assert node.endswith(b'>>')
        if links:
            array=add(b'[ '+b' '.join(map(ref,links))+b' ]')
            node=node[:-2]+b' /Annots '+ref(array)+b' >>'
        o[page]=node
    outroot=outline(o,pages,add)
    labels=' '.join(f'{i-1} << /P ({loc(i)}) >>' for i in range(1,len(pages)+1))
    o[root]=(b'<< /Type /Catalog /Pages '+ref(tree)+b' /Outlines '+ref(outroot)+
             b' /PageMode /UseOutlines /PageLayout /SinglePage /PageLabels << /Nums ['+
             labels.encode()+b'] >> /OpenAction ['+ref(pages[0])+b' /Fit] '+
             b'/ViewerPreferences << /DisplayDocTitle true >> >>')
    info=add(b'<< /Title '+txt('Gravity 2 / Independent review')+b' /Subject '+
             txt('The Eternal XOR and Light that holds itself')+b' >>')
    write_pdf(out,o,root,info)

def display(pdf,page):
    return run('pdftoppm','-r','108','-f',str(page),'-l',str(page),'-singlefile',pdf)

def check(pdf,index=None):
    o,root,tree,kids=objects(pdf)
    starts=plans()
    assert re.search(rb'/Outlines\s+'+REF,o[root])
    outroot=int(re.search(rb'/Outlines\s+'+REF,o[root])[1])
    dest={v:i for i,v in enumerate(kids,1)}
    def chain(parent,rows):
        node=o[parent]
        ptr=int(re.search(rb'/First\s+'+REF,node)[1])
        assert int(re.search(rb'/Count\s+(-?\d+)',node)[1])==(len(rows) if parent==outroot else -len(rows))
        last=None
        for ix,(page,label) in enumerate(rows):
            obj=o[ptr]
            assert txt(label) in obj and b'/Parent '+ref(parent) in obj
            assert b'/Dest ['+ref(kids[page-1])+b' /Fit]' in obj
            if last:assert b'/Prev '+ref(last) in obj
            if parent==outroot and page>1:
                end=rows[ix+1][0] if ix+1<len(rows) else TOTAL+1
                chain(ptr,[(j,loc(j)+'   '+headings[j-1]) for j in range(page,end)])
            last=ptr
            if ix+1<len(rows):ptr=int(re.search(rb'/Next\s+'+REF,obj)[1])
        assert b'/Last '+ref(last) in node
    headings=titles()
    chain(outroot,GROUPS)
    links=0
    web=0
    notes=list(contents())
    for i,page in enumerate(kids,1):
        assert f'{i-1} << /P ({loc(i)}) >>'.encode() in o[root]
        targets=[]
        for v in ann_refs(o,page):
            node=o[v]
            assert b'/Subtype /Link' in node
            if b'/S /URI' in node:
                assert b'/URI (https://' in node
                web+=1
                continue
            target=re.search(rb'/S /GoTo /D \['+REF+rb' /Fit\]',node)
            assert target
            targets.append(dest[int(target[1])])
        links+=len(targets)
        if i==1:
            expected=[2,5,19,30]+[29+j for j in (5,9,11,15,19,21,28,30,32,36,43,50,55,58)]
            expected+=[82]+list(range(FIRST_FIG,FIRST_FIG+8))+[83]+list(range(FIRST_FIG+8,TOTAL+1))
        elif 5<=i<30:
            expected=[29+int(n[3]) for n in notes[i-5][-1]]+[2,30]
        elif i==82:expected=list(range(FIRST_FIG,FIRST_FIG+8))
        elif i==83:expected=list(range(FIRST_FIG+8,TOTAL+1))
        else:expected={2:[30],4:[5],31:[5],86:[5,2]}.get(i,[])
        expected+=[j for rect,j in index_links(i)]
        assert targets==expected,(i,targets,expected)
    assert b'/GoToR' not in pdf.read_bytes()
    def urls(path):
        return Counter(re.findall(rb'https://[^\s]+',run('pdfinfo','-url',path)))
    assert urls(pdf)==urls(FULL)+urls(CHECK) and sum(urls(pdf).values())==web
    results=dict(pages=len(kids),bookmarks=len(GROUPS)+len(kids)-1,internal_links=links,
                 web_links=web,raster_dpi=108,comparison=[])
    for stem,(base,n) in starts.items():
        for j in range(n):
            p=base+j
            combined=display(pdf,p)
            assert combined.startswith(b'P6\n')
            orig=index if stem==INDEX else HERE/stem
            if orig:
                assert combined==display(orig,j+1),('Page content differs',p)
            results['comparison'].append(dict(label=loc(p),source='index.tex' if stem==INDEX else stem,
                page=j+1,raster_sha256=hashlib.sha256(combined).hexdigest()))
    assert len(results['comparison'])==TOTAL
    return results

def main():
    with tempfile.TemporaryDirectory(prefix='gravity2-collection-') as path:
        w=Path(path)
        for _ in range(2):
            run('xelatex','-no-shell-escape','-halt-on-error','-interaction=nonstopmode',
                '-output-directory='+str(w),'index.tex')
        log=(w/'index.log').read_text(errors='replace')
        assert not re.search('Overfull|Missing character|undefined references',log)
        run('pdfunite',w/INDEX,*list(plans())[1:],w/'join.pdf')
        bind(w/'join.pdf',w/NAME)
        audit=check(w/NAME,w/INDEX)
        print('Matched all pages',{k:v for k,v in audit.items() if k!='comparison'})
        shutil.copyfile(w/NAME,HERE/NAME)
        (HERE/'collection.json').write_text(json.dumps(audit,indent=2)+'\n')

if __name__=='__main__':main()
