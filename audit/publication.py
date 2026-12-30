"""Build both manuscripts and re-run all three figure generators in isolation.
Requires Poppler, pdfLaTeX, Pillow, NumPy, Matplotlib and the local source data.
Only the JSON report in this directory persists. No network or owner edits.
Run under Matplotlib 3.9.4 and optionally pass a Python interpreter with
Matplotlib 3.10.8 for the first five figures, matching the PDF metadata.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from io import BytesIO
from hashlib import sha256
import json, os, re, shutil, subprocess, sys, zlib
import PIL.Image
import matplotlib, numpy

OUT=Path(__file__).resolve().parent
ROOT=OUT.parents[1]
PAPER=OUT.parent
FIG=PAPER/'figures'
D=ROOT/'python_algos/door1_horizon'
S=ROOT/'python_algos/sedenion_sm'
CERT=ROOT/'ym_closure_20261213'
DPI=108
DOCS=['a_sphere_doubling','the_dark_cell']


def digest(f):
    return sha256(f.read_bytes()).hexdigest()


def call(*args,where=None):
    p=subprocess.run(list(map(str,args)),cwd=where,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if p.returncode:
        raise RuntimeError((p.stdout[-900:]+p.stderr[-900:]).decode(errors='replace'))
    return p.stdout


def compare(old,new):
    def data(f):
        info=call('pdfinfo',f).decode()
        pages=int(re.search(r'Pages:\s*(\d+)',info).group(1))
        chars=call('pdftotext','-layout',f,'-')
        return pages,chars
    a,t1=data(old); b,t2=data(new)
    diffs=[]; dims=[]
    for i in range(1,min(a,b)+1):
        def page(f):
            im=PIL.Image.open(BytesIO(call('pdftoppm','-r',DPI,'-f',i,'-l',i,'-png','-singlefile',f)))
            return numpy.asarray(im.convert('RGB'))
        x=page(old); y=page(new)
        dims.append([x.shape[:2],y.shape[:2]])
        diffs.append(int(numpy.any(x!=y,axis=2).sum()) if x.shape==y.shape else None)
    return dict(pages=[a,b],layout_text_identical=t1==t2,words_identical=t1.split()==t2.split(),
                differing_pixels_by_page=diffs,
                dimensions_height_width=dims,pixel_match=a==b and all(i==0 for i in diffs))


def plot_data(pdf):
    """Read clipped path and marker coordinates relative to each axes origin.
    Handles the specific Matplotlib page streams in M1, M2 and M5 only.
    M3 and M4 contain embedded images, which are compared separately.
    """
    plots=[]; markers=[]
    for buf in re.findall(rb'stream\r?\n(.*?)\r?\nendstream',pdf.read_bytes(),re.S):
        try:
            text=zlib.decompress(buf).decode('latin1')
        except zlib.error:
            continue
        if not text.startswith('/DeviceRGB CS'): continue
        canvas=None
        for line in text.splitlines():
            clip=re.search(r'q ([0-9.]+) ([0-9.]+) ([0-9.]+) ([0-9.]+) re W n',line)
            if clip:
                x,y,w,h=map(float,clip.groups())
                canvas=numpy.array([x,y])
                vec=-canvas
                plots.append([w,h])
                continue
            if canvas is None: continue
            if line.startswith('Q'):
                canvas=None
                continue
            marker=re.search(r'1 0 0 1 ([-.0-9]+) ([-.0-9]+) cm /M[0-9]+ Do',line)
            if marker:
                vec=vec+numpy.array(list(map(float,marker.groups())))
                markers.append(vec)
            if re.fullmatch(r'[-.0-9 ]+ [mlc]',line):
                vals=numpy.array(list(map(float,line.split()[:-1]))).reshape(-1,2)
                plots.extend(vals-canvas)
    return numpy.asarray(plots),numpy.asarray(markers)


def plot_compare(a,b):
    if a.stem in ('sign_table','left_and_right'):
        def images(f):
            with TemporaryDirectory(prefix='matrices-') as path:
                call('pdfimages','-png',f,Path(path)/'im')
                return [sha256(PIL.Image.open(q).convert('RGB').tobytes()).hexdigest()
                        for q in sorted(Path(path).glob('im-*.png'))]
        x=images(a); y=images(b)
        assert x and x==y
        return dict(identical_embedded_images=len(x))
    if a.stem in ('one_in_eight','sphere_tears','which_counts_attract'):
        (x,m),(y,n)=plot_data(a),plot_data(b)
        assert len(x) and x.shape==y.shape and m.shape==n.shape
        delta=numpy.max(abs(x-y))
        marker_delta=numpy.max(abs(m-n)) if len(m) else None
        out=dict(clipped_path_and_size_pairs=len(x),max_path_error_points=delta,
                 marker_count=len(m),max_marker_error_points=marker_delta)
        if a.stem=='sphere_tears':
            out['distinct_marker_centers']=len(numpy.unique(numpy.round(m,7),axis=0))
        return out
    return {}


def main():
    data=dict(dpi=DPI,matplotlib=matplotlib.__version__,numpy=numpy.__version__,documents={},
              generators={},figures={},inputs_sha256={})
    def record(f):
        data['inputs_sha256'][str(f.relative_to(ROOT))]=digest(f)
    with TemporaryDirectory(prefix='gravity2-publication-') as work:
        work=Path(work)
        os.environ['MPLCONFIGDIR']=str(work/'mpl')
        os.environ['MPLBACKEND']='Agg'
        article=work/'delivered'; article.mkdir()
        shutil.copytree(FIG,article/'figures')
        used=[]
        for stem in DOCS:
            src=PAPER/(stem+'.tex'); pdf=PAPER/(stem+'.pdf')
            record(src); record(pdf)
            names=re.findall(r'\\includegraphics(?:\[[^\]]*\])?\{([^}]+)\}',src.read_text())
            used+=names
            shutil.copyfile(src,article/src.name)
            for _ in range(3):
                call('pdflatex','-no-shell-escape','-file-line-error','-interaction=nonstopmode',
                     '-halt-on-error',src.name,where=article)
            lines=(article/(stem+'.log')).read_text(errors='replace').splitlines()
            warnings=[s for s in lines if 'Warning:' in s or 'Overfull' in s]
            d=compare(pdf,article/pdf.name)
            d.update(figure_order=names,warnings=warnings,underfull=sum('Underfull' in s for s in lines))
            data['documents'][stem]=d
            print(stem,d['pages'],d['pixel_match'],d['layout_text_identical'],flush=True)
        assert sorted(used)==sorted(f.stem for f in FIG.glob('*.pdf'))
        target=work/'gravity_2/figures'
        target.mkdir(parents=True)
        def copy(f):
            record(f)
            new=work/f.relative_to(ROOT)
            new.parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(f,new)
            return new
        for path in [S/'generations_going_up.py',S/'cd_core.py',S/'sphere_tear_and_the_machine.py']:
            copy(path)
        for src in [S/'paper_figures_sphere_doubling.py',next(D.glob('ym160*.py')),next(D.glob('ym164*.py'))]:
            script=copy(src)
            certs=re.findall(r'with open\(os.path.join\(CERT_DIR, "([^"]+\.json)"\)',src.read_text())
            for name in certs:
                copy(CERT/name)
            args=[target] if src.parent==S else []
            before=set(target.glob('*.pdf'))
            python=sys.argv[1] if args and len(sys.argv)>1 else sys.executable
            version=call(python,'-B','-c','import matplotlib; print(matplotlib.__version__)',where=work)
            result=call(python,'-B',script,*args,where=work)
            made=sorted(f.name for f in (set(target.glob('*.pdf'))-before))
            data['generators'][src.name]=dict(inputs=certs,generated=made,
                matplotlib=version.decode().strip(),errors_reported=[i for i in result.decode().splitlines()
                if 'worst' in i])
        assert sorted(used)==sorted(f.stem for f in target.glob('*.pdf'))
        for name in used:
            f=FIG/(name+'.pdf'); record(f)
            d=compare(f,target/f.name)
            d.update(plot_compare(f,target/f.name))
            data['figures'][name]=d
            print(name,d['differing_pixels_by_page'],d['layout_text_identical'],flush=True)
        assert all(digest(ROOT/name)==h for name,h in data['inputs_sha256'].items())
    (OUT/'publication.json').write_text(json.dumps(data,indent=2)+'\n')


if __name__=='__main__':
    main()
