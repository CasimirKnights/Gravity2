"""Generate one PDF from the independent report and its appendix. Run after diagnostics.py.
Requires pandoc, XeLaTeX, Poppler, TeX Gyre Pagella, Avenir Next and Menlo.
Temporary TeX products never share the source directory with the audited manuscripts.
"""
import re, shutil, subprocess, tempfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
def cmd(*args):
    result=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.PIPE,cwd=HERE)
    if result.returncode:
        print((result.stdout+result.stderr).decode(errors='replace')[-1900:])
        raise SystemExit(result.returncode)
    return result.stdout.decode(errors='replace')

def render(brief=False):
    with tempfile.TemporaryDirectory(prefix='gravity2-review-') as temp:
        dest=Path(temp)
        pages=cmd('pandoc','-f','markdown+tex_math_dollars','-t','latex','--template=report.tex',
                  '--wrap=none','FIXES.md' if brief else 'REPORT.md')
        app=cmd('pandoc','-f','markdown+tex_math_dollars','-t','latex','--wrap=none','THRESHOLD.md')
        app=app.replace(r'\section{Where the clock iteration changes behavior}',r'\section{Appendix / Exact clock threshold}')
        app=app.replace(r'\subsection{Convergence below threshold}',r'\newpage'+'\n'+r'\subsection{Convergence below threshold}')
        pages=pages.replace('\n'+r'\section{','\n'+r'\newpage'+'\n'+r'\section{').replace(r'\newpage'+'\n','',1)
        if brief:
            pages=pages.replace('Gravity 2 / Independent technical audit','Gravity 2 / Revision checklist')
            pages=pages.replace('TECHNICAL AUDIT','REVISION CHECKLIST')
        else:
            pages=pages.replace(r'\end{document}',r'\newpage\fontsize{10.65}{13.05}\selectfont\setlength{\parskip}{4pt}\setlength{\abovedisplayskip}{6pt}\setlength{\belowdisplayskip}{6pt}'+'\n'+app+'\n'+r'\end{document}')
        for name in ('cap_and_clock','counts_and_fit','stiffness_coverage','paired_medians','sky_and_noise'):
            pages=pages.replace(name+'.png',name+'.pdf')
        pages=pages.replace(r'\toprule\noalign{}',r'\toprule\noalign{}\rowcolor[HTML]{E7F2F2}')
        pages=pages.replace(r'\_',r'\_\allowbreak{}')
        (dest/'audit.tex').write_text(pages)
        for i in range(2):
            cmd('xelatex','-no-shell-escape','-interaction=nonstopmode','-file-line-error','-halt-on-error',
                '-output-directory='+str(dest),str(dest/'audit.tex'))
        log=(dest/'audit.log').read_text(errors='replace')
        for line in log.splitlines():
            if re.search(r'(Overfull|Underfull|Warning:|Missing character)',line): print(line[:138])
        pdf=dest/'audit.pdf'
        body=cmd('pdftotext','-layout',str(pdf),'-')
        for i,page in enumerate(body.rstrip('\f').split('\f'),1):
            lines=[r.strip() for r in page.splitlines() if r.strip()]
            print(i,len(lines),len(page.split()),' '.join(lines[1:2])[:72])
        expected=(HERE/('FIXES.md' if brief else 'REPORT.md')).read_text().count('\n# ')+(1 if brief else 3)
        assert i==expected,(i,expected)
        assert not re.search(r'Overfull|Missing character|undefined references|undefined on input',log)
        shutil.copyfile(pdf,HERE/('Revision_Checklist.pdf' if brief else 'Gravity_2_Audit.pdf'))
if __name__=='__main__':
    render()
    render(brief=True)
