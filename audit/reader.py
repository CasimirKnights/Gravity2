"""Build the 25-page reading copy and compare every manuscript panel with
the corresponding source PDF at 108 dpi. Original PDFs remain untouched.
"""
from pathlib import Path
import re, tempfile, subprocess, json, shutil, csv, zlib, hashlib
from collections import Counter
HERE=Path(__file__).resolve().parent
MAIN='a_sphere_doubling'
DARK='the_dark_cell'
TITLES={
'M':('What the opening claims','Measuring the tear','The closing lift','Signs in the table',
     'From actions to fields','Why three generations?','Selecting a metric','Where a wall would form',
     'Mass, energy and modes','What the chip tested','Reading the rate plots','Coherence and memory',
     'Benchmarks and tests','Scope of verification'),
'D':('From light to geometry','Which radii enter?','The three closures','Abundance and shots',
     'Reading the four panels','The batches and the sky','Testing the predictions','Comparing candidates',
     'Evidence across programs','Counting the evidence','What the score can say')}
def contents():
    with (HERE/'notes.tsv').open(newline='') as f:rows=list(csv.DictReader(f,delimiter='\t'))
    assert len(rows)==75
    heads=re.findall('^# (.*)$',(HERE/'REPORT.md').read_text(),flags=re.M)
    index={}
    for i,h in enumerate(heads,1):
        m=re.match(r'(\d+[A-Z]?)  /  ',h)
        if m:index[m[1]]=i
    def sample(key):
        return [x for x in rows if x['page']==key]
    for prefix,titles in TITLES.items():
        src,short=(MAIN,'Main') if prefix=='M' else (DARK,'Companion')
        limit=len((HERE.parent/(src+'.tex')).read_text().splitlines())
        for page,title in enumerate(titles,1):
            key=prefix+str(page)
            obs=sample(key)
            assert len(obs)==3,key
            notes=[]
            for r in obs:
                bounds=[int(x) for x in r['lines'].split('–')]
                assert 1<=min(bounds)<=max(bounds)<=limit
                assert r['action'] in ('Keep','Test','Clarify','Qualify','Correct')
                notes.append([r['action'],prefix+r['lines'],r['section'],str(index[r['section']]),r['title'],r['comment']])
            yield key,src,short,page,title,len(titles),notes

def page_tex(src,short,page,title,n,notes,key):
    def call(name,*args):
        return '\\'+name+''.join('{'+str(k).replace('%',r'\%')+'}' for k in args)
    body=call('sheet',src,page,short,title,f'{page:02d} / {n:02d}',key)
    body+='\n'+'\n\\inter\n'.join(call('review',*r) for r in notes)+'\n'+call('finishnotes',key[0])
    return body

def targets(raw):
    rx=rb'/S\s*/GoToR\s*/F\s*\(([^)]+)\)\s*/D\s*\[(\d+)\s*/Fit\]'
    found=list(re.findall(rx,raw))
    for stream in re.finditer(rb'\bstream\r?\n',raw):
        try:part=zlib.decompress(raw[stream.end():])
        except zlib.error:continue
        found+=re.findall(rx,part)
    return Counter((a.decode(),int(i)+1) for a,i in found)

def run(*args):
    r=subprocess.run(args,cwd=HERE,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if r.returncode:
        print((r.stdout+r.stderr).decode(errors='replace')[-1650:])
        raise SystemExit(r.returncode)
    return r.stdout

def pixels(f,page):
    return run('pdftoppm','-r','108','-W','918','-H','1188','-f',str(page),'-l',str(page),
          '-singlefile',f)

def check(pdf,verbose=True):
    data=list(contents())
    expected=Counter([('Gravity_2_Audit.pdf',1)]*25+[('Revision_Checklist.pdf',1)]*25+
                     [('Gravity_2_Audit.pdf',int(r[3])) for *_,notes in data for r in notes])
    got=targets(pdf.read_bytes())
    assert expected==got,(expected-got,got-expected)
    pages=run('pdftotext','-layout',pdf,'-').decode().rstrip('\f').split('\f')
    assert len(pages)==25
    tally=dict(dpi=108,original_panel_px=[918,1188],pdf_links=sum(got.values()),notes=75,pages=[])
    for i,(key,src,short,page,title,n,notes) in enumerate(data,1):
        assert all(('Audit '+note[2]) in pages[i-1] for note in notes),key
        a=pixels(HERE.parent/(src+'.pdf'),page)
        b=pixels(pdf,i)
        assert len(a)==len(b) and b.startswith(b'P6\n918 1188\n255\n')
        diffs=0 if a==b else sum(x!=y for x,y in zip(a,b))
        tally['pages'].append(dict(page=key,document=src,number=page,review=i,
              differing_rgb_bytes=diffs,sha256_original_ppm=hashlib.sha256(a).hexdigest(),
              sections=[v[2] for v in notes],destinations=[int(v[3]) for v in notes]))
        if verbose:print(key,diffs,flush=True)
    return tally

def main():
    with tempfile.TemporaryDirectory(prefix='gravity2-reader-') as tmp:
        tmp=Path(tmp)
        template=(HERE/'reader.tex').read_text()
        pages=[page_tex(*args,key) for key,*args in contents()]
        path=tmp/'reading.tex'
        path.write_text(template.replace('% INSERT PAGES','\n\\newpage\n'.join(pages)))
        for _ in range(2):
            run('xelatex','-no-shell-escape','-interaction=nonstopmode','-file-line-error','-halt-on-error',
                '-output-directory='+str(tmp),str(path))
        log=(tmp/'reading.log').read_text(errors='replace')
        warnings=[s for s in log.splitlines() if re.search('Overfull|Missing character|Warning:',s)]
        if warnings: print('\n'.join(warnings[:8]))
        assert not any('Overfull' in w or 'Missing character' in w for w in warnings)
        pdf=tmp/'reading.pdf'
        d=check(pdf)
        assert not any(p['differing_rgb_bytes'] for p in d['pages'])
        print('Checked all manuscript panels and page destinations.')
        shutil.copyfile(pdf,HERE/'Reading_Copy.pdf')
        (HERE/'reader.json').write_text(json.dumps(d,indent=2)+'\n')

if __name__=='__main__':main()
