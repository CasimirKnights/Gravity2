"""Render audit figures directly from independent numerical results. No source artwork is edited."""
from pathlib import Path
import json, numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter, FixedLocator, FuncFormatter
from clock import step
from model import cap_x2, M0, KAPPA, VOL

HERE=Path(__file__).resolve().parent
INK='#122e45'
GREY='#445f70'
BLUE='#006d73'
AMBER='#b64124'
LIGHT='#d6e3e7'
BAND='#e8f4f3'
PALLID='#ecf1f4'
PLUM='#68488b'
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':9.2,'axes.labelcolor':INK,
 'axes.spines.top':False,'axes.spines.right':False,'axes.spines.left':False,
 'axes.edgecolor':LIGHT,'text.color':INK,'xtick.color':GREY,'ytick.color':GREY,
 'xtick.major.size':0,'ytick.major.size':0,'xtick.major.pad':5,'ytick.major.pad':5,
 'mathtext.fontset':'dejavusans','pdf.fonttype':42,'axes.axisbelow':True,
 'legend.frameon':False,'legend.fontsize':8.6,'legend.handlelength':2.2,
 'legend.handletextpad':.6,'legend.borderaxespad':0,'legend.borderpad':0})

def read(name):
    return json.loads((HERE/(name+'.json')).read_text())

def save(fig,stem):
    fig.savefig(HERE/(stem+'.pdf'),metadata={'CreationDate':None,'ModDate':None})
    fig.savefig(HERE/(stem+'.png'),dpi=175)
    plt.close(fig)

def label(fig,y,num,name,sub):
    fig.text(.008,y,num+'    '+name,fontsize=12.4,fontweight='bold',va='top')
    fig.text(.008,y-.037,sub,fontsize=9.15,color=GREY,va='top')

def axes(fig,rect,xlab):
    ax=fig.add_axes(rect)
    ax.grid(axis='y',lw=.7,color=LIGHT)
    ax.set_xlabel(xlab,labelpad=7)
    return ax

def physical():
    fig=plt.figure(figsize=(7.0,7.35))
    g=read('model')['gr']
    peak=g['figure6']['corrected_peak_N']
    old=g['figure6']['printed_curve_peak_N']
    val=g['figure6']['printed_curve_height_at_mark']
    label(fig,.987,'A','The cap curve and its marker use different normalizations',
          r'Main Figure 6  /  Compactness $2GM/R$ against the stiffness count')
    ax=axes(fig,[.094,.604,.884,.242],'Stiffness count')
    theta=np.linspace(.01,.96*np.pi,2400)
    n=2*M0/(KAPPA*VOL*cap_x2(theta))
    y=np.sin(theta)**2
    ax.axvspan(*g['stiffness'],color=BAND,zorder=-4)
    ax.text(.605,.12,'scan span',color=BLUE,fontsize=8.7)
    ax.axhline(8/9,c=GREY,ls=(0,(1,2)),lw=1.1)
    ax.text(3.85,8/9+.035,'8/9 regular static limit',size=8.25,ha='right',color=GREY)
    ax.plot(n/2,y,c=AMBER,ls=(0,(4,2)),lw=2,label='As drawn')
    ax.plot(n,y,c=BLUE,lw=2.1,label='Corrected spatial cap')
    ax.plot(peak,1,'o',ms=8,mec=BLUE,mfc='white',mew=2,label='Closure marker')
    ax.plot([peak,peak],[val,1],c=INK,lw=1,ls=(0,(2,2)))
    ax.plot(peak,val,'o',ms=5,c=AMBER)
    ax.plot(old,1,'o',ms=5,c=AMBER)
    ax.text(old,1.084,'0.695',ha='center',fontsize=8.6,color=AMBER,weight='bold')
    ax.text(peak,1.084,'1.389',ha='center',fontsize=8.6,color=BLUE,weight='bold')
    ax.annotate('0.797',xy=(peak,val),xytext=(1.53,.54),ha='center',color=AMBER,
                arrowprops=dict(arrowstyle='-',color=AMBER,lw=1.0),fontsize=8.5)
    ax.set(xlim=(.38,4.02),ylim=(0,1.22),yticks=[0,.25,.5,.75,1.])
    ax.legend(loc='lower left',bbox_to_anchor=(0,1.062),ncol=3,columnspacing=1.4)
    label(fig,.477,'B','A finite cutoff can classify both paths incorrectly',
          'YM209  /  Clock at a fixed input, starting from one')
    ax=axes(fig,[.094,.085,.884,.267],'Classical update number')
    x=np.arange(601)
    for s,c,spec,tag in [(4.,BLUE,'-','Critical, 6.0206 dB'),
                       (10**.6,AMBER,'--','Convergent, 6.00 dB')]:
        yy=[1.]
        for _ in x[1:]: yy.append(step(yy[-1],s)[0])
        first=np.nonzero(np.array(yy)>16)[0][0]
        ax.plot(x,yy,c=c,ls=spec,lw=2.1,label=tag)
        ax.scatter(first,yy[first],facecolor='white',edgecolor=c,lw=1.6,s=43,zorder=5)
        ax.text(first+2,yy[first]-(5.1 if s==4. else 2.9),str(first),ha='center',color=c,fontsize=9.2,weight='bold')
    ax.axvline(64,c=GREY,lw=1.05,ls=(0,(2,2)))
    ax.text(69,25,'64 updates',color=GREY,size=8.3)
    ax.axhline(16,c=GREY,lw=1.05,ls=(0,(2,2)))
    ax.text(6,17.3,'cutoff',color=GREY,size=8.3)
    ax.text(589,19.35,'limit 18.516',color=AMBER,size=8.3,ha='right')
    ax.set(xlim=(0,600),ylim=(0,30),yticks=[0,8,16,24])
    ax.legend(loc='lower left',bbox_to_anchor=(0,1.065),ncol=2)
    save(fig,'cap_and_clock')

def counts():
    h=read('hardware'); r=h['radiation']
    out=read('contrast')['spectrum']
    fig=plt.figure(figsize=(7.0,7.35))
    label(fig,.987,'C','Changing the denominator changes the headline rate',
          'Target counts per accepted shot and per submitted shot, using the same numerator')
    ax=fig.add_axes([.162,.606,.783,.234])
    groups=[('One cell',1),('Two cells',2),('Three cells',3)]
    det=list(h['merger'].values())[:3]
    rows=[(name,row['conditional'],row['all_shots']) for (name,k),row in zip(groups,det)]
    for name,key in [('Bit 0','lock_b0_mirror_on'),('Word 1011','word32_1011_mirror_on')]:
        a=h['chsh'][key];rows.append((name,a['conditional'],a['all_target']))
    ax.grid(axis='x',lw=.7,color=LIGHT)
    ax.spines['bottom'].set_visible(False)
    for i,(name,p,u) in enumerate(rows):
        y=4-i
        ax.plot([u,p],[y,y],lw=2.0,c='#a0b7c0',zorder=1)
        ax.plot(u,y,'o',color=BLUE,ms=6.4,label='All shots' if i==0 else None)
        ax.plot(p,y,'o',mec=AMBER,mew=1.65,mfc='white',ms=6.4,label='Kept shots' if i==0 else None)
        if p<.2:
            ax.text(p+.04,y,f'{100*u:.2f}%   /   {100*p:.2f}%',va='center',color=INK,size=8.45)
        else:
            ax.text(u-.026,y,f'{100*u:.2f}%',ha='right',va='center',color=BLUE,size=8.45)
            ax.text(p+.025,y,f'{100*p:.2f}%',ha='left',va='center',color=AMBER,size=8.45)
    ax.set_yticks([4,3,2,1,0],labels=[x[0] for x in rows])
    ax.set(xlim=(0,1.13),ylim=(-.43,4.47),xticks=np.arange(0,1.01,.2))
    ax.xaxis.set_major_formatter(PercentFormatter(1,0))
    ax.legend(loc='lower left',bbox_to_anchor=(-.03,1.085),ncol=2)
    label(fig,.493,'D','Four bins can look linear and still miss a count test',
          'Signal minus twin, conditional on acceptance. Error bars show one standard error from shot noise.')
    ax=axes(fig,[.106,.085,.858,.28],'Mode energy in the simulated units')
    e=np.array(r['energy']); excess=np.array(r['difference'])
    uncertainty=np.sqrt(sum(np.array(r[k])*(1-np.array(r[k]))/r['kept'][i] for i,k in enumerate(['sig','twin'])))
    arr=np.linspace(e[0],e[-1],301)
    a,b=np.polyfit(e,np.log(excess),1)
    ax.set_yscale('log')
    ax.errorbar(e,excess,yerr=uncertainty,fmt='o',c=INK,ms=6.3,capsize=3,lw=1.5,
                mec='white',mew=.7,zorder=5,label='Observed')
    ax.plot(arr,np.exp(a*arr+b),c=BLUE,lw=2.2,label='Log fit')
    for tag,c,style,txt in [('fit_free',AMBER,'--','Count fit'),('fit_fixed',PLUM,':','Fixed T, count fit')]:
        vals=out[tag]
        ax.plot(arr,vals['mode_difference'][0]*np.exp(-(arr-e[0])/vals['T']),
                c=c,lw=1.95,ls=style,label=txt)
    ax.set(xlim=(.05,.484),ylim=(.00075,.249),xticks=[.075,.219,.349,.461])
    ax.yaxis.set_major_locator(FixedLocator([.001,.003,.01,.03,.1]))
    ax.yaxis.set_major_formatter(FuncFormatter(lambda x,pos:f'{x*100:g}%'))
    ax.minorticks_off()
    ax.legend(loc='lower left',bbox_to_anchor=(0,1.074),ncol=4,columnspacing=1.2)
    save(fig,'counts_and_fit')

def stiffness():
    result=read('stiffness')
    rows=result['n3_intervals_for_y2_0_to_1']
    fig=plt.figure(figsize=(7.,3.54))
    ax=fig.add_axes([.205,.601,.77,.303])
    ax.spines['bottom'].set_visible(False)
    labels=[]
    for i,(name,w) in enumerate([(n,k) for k in (2,4,8) for n in ("the cell's","equal, 1/40")]):
        sub=[r for r in rows if r['couplings']==name and r['window']==w]
        for x in sub:
            y=5-i+(x['h']-4.5)*.026
            ax.plot([x['N0'],x['N1']],[y,y],c=BLUE,lw=2.3,solid_capstyle='round')
        labels.append(('Cell' if i%2==0 else 'Equal')+'  /  window '+str(w))
    ax.set(ylim=(-.48,5.48),yticks=list(range(5,-1,-1)),yticklabels=labels,
           xlim=(.555,2.01),xticks=[.6,.8,1.,1.2,1.4,1.6,1.8,2.])
    ax.tick_params(labelsize=8.15)
    for k,label,loc,ha in [('corner','Corner',5.9,'center'),('cap','Cap',5.9,'right'),('area','Area',5.9,'left')]:
        target=result['targets'][k]['Nstar']
        ax.axvline(target,lw=1.2,c=AMBER if k!='cap' else PLUM,ls='--')
        ax.text(target,loc,label,color=AMBER if k!='cap' else PLUM,ha=ha,size=8.7,weight='bold')
    ax.grid(axis='y',color=LIGHT,lw=.55)
    fig.text(.008,.461,'Only the equal-coupling, window 4 group intersects the cap target',
             va='top',fontsize=10.4,weight='bold')
    ax=fig.add_axes([.205,.154,.77,.226])
    ax.grid(axis='y',color=LIGHT,lw=.55)
    target=result['targets']['cap']['Nstar']
    ax.axvline(target,lw=1.35,c=PLUM,ls='--')
    for rec in rows:
        if rec['window']!=4 or rec['couplings']!='equal, 1/40':continue
        h=rec['h']
        ax.plot([rec['N0'],rec['N1']],[h,h],c=BLUE,lw=2.8,solid_capstyle='round')
        y=np.array([0,.25,1.])
        ax.plot(rec['N0']+(rec['N1']-rec['N0'])*y,h+0*y,'o',mfc='white',mec=BLUE,ms=4,markeredgewidth=1.05)
    ax.annotate('Cap at 1.389362',xy=(target,3.3),xytext=(1.391,2.35),color=PLUM,size=8.3)
    ax.set(xlim=(1.3683,1.4015),xticks=[1.37,1.38,1.39,1.40],ylim=(.3,8.7),yticks=[1,3,6,8])
    ax.set_ylabel('Doublets',labelpad=10,fontsize=8.8)
    ax.set_xlabel('Stiffness count',labelpad=5,fontsize=9.2)
    ax.tick_params(labelsize=8)
    save(fig,'stiffness_coverage')

def resampling():
    data=read('resample')['by_stratum']
    fig=plt.figure(figsize=(7.,2.95))
    ax=fig.add_axes([.207,.242,.675,.64])
    ticks=[3,2,1,0]
    ax.set(xlim=(-20,20),ylim=(-.55,3.55),yticks=ticks,xticks=np.arange(-20,21,5),
           yticklabels=['Limb  (78)','Middle  (21)','Far  (5)','Pooled  (104)'])
    ax.axvline(0,color=GREY,lw=1,ls='--')
    ax.grid(axis='y',color=LIGHT,lw=.65)
    ax.set_xlabel('Median error of boost minus median error of ZNE  (percentage points)',fontsize=8.8,labelpad=7)
    ax.tick_params(labelsize=8.9)
    fig.text(.21,.956,'Lower error with boost',size=9.2,color=BLUE,ha='left',va='top',weight='bold')
    fig.text(.88,.956,'Lower error with ZNE',size=9.2,color=PLUM,ha='right',va='top',weight='bold')
    for y,key in zip(ticks,('limb','mid','far','combined')):
        s=data[key]['boost_minus_ZNE_pp']
        a,m,b=s['bootstrap_q025_q50_q975']
        p=s['point']
        ax.plot([a,b],[y,y],color=INK,lw=1.9)
        ax.plot([a,b],[y,y],color=INK,lw=0,marker='|',markersize=9,mew=1.4)
        ax.plot(p,y,'o',color=BLUE if p<0 else PLUM,mec='white',mew=1.3,ms=8.6)
        ax.text(21.5,y,f'{p:+.2f}'.replace('-','−'),size=9.3,va='center',ha='left',color=INK)
    save(fig,'paired_medians')

def sky_and_noise():
    # Keep the one-dimensional measurements off the conditional ratio line.
    fig=plt.figure(figsize=(7.,7.05))
    label(fig,.992,'E','The two intervals constrain the horizontal axis alone',
          r'Companion Figure 3  /  Marginal $N_{\rm eff}$ intervals and conditional density ratio')
    xlo,xhi=2.44,3.35
    top=fig.add_axes([.118,.814,.85,.083])
    top.spines['bottom'].set_visible(False)
    top.set(xlim=(xlo,xhi),ylim=(-.5,1.5),xticks=[],yticks=[])
    for j,(x,name,c) in enumerate([(2.81,'Combined CMB',PLUM),(2.92,'P-ACT-LB DR2',BLUE)]):
        top.errorbar(x,j,xerr=.12,fmt='o',color=c,capsize=4,ms=6,lw=1.7,mew=1.25)
        top.text(xlo,j,name,color=c,ha='left',va='center',fontsize=8.65,weight='bold')
        top.text(xhi,j,f'{x:.2f} ± 0.12',ha='right',va='center',fontsize=8.65)
    bot=axes(fig,[.118,.597,.85,.201],r'Effective number of relativistic species, $N_{\rm eff}$')
    bot.set(xlim=(xlo,xhi),ylim=(4.8,5.69),xticks=np.arange(2.5,3.4,.1),yticks=[4.9,5.1,5.3,5.5])
    for c,x in [(BLUE,2.92),(PLUM,2.81)]:
        bot.axvline(x,color=c,lw=1.,ls=(0,(1.5,3)),zorder=-1)
    bot.set_ylabel(r'$\omega_c/\omega_b$',labelpad=10)
    bot.axvspan(3.044-.045,3.044+.045,color='#d8eeeb',zorder=-3)
    x=np.array([xlo,xhi])
    bot.plot(x,2.75+3.75*.875*(4/11)**(4/3)*x,color=INK,lw=2)
    bot.text(2.478,5.112,r'$R_{\rm eq}=1/5$',color=INK,size=9.35)
    bot.plot(3.046,.1200/.02237,'D',color=AMBER,ms=6,mec='white',mew=.85,zorder=4)
    bot.annotate('Planck, fixed species',xy=(3.046,.1200/.02237),xytext=(3.021,5.525),
                 color=AMBER,fontsize=8.55,ha='right',arrowprops=dict(arrowstyle='-',color=AMBER),
                 bbox=dict(facecolor='white',edgecolor='none',pad=1.1,alpha=.96))
    bot.text(3.103,4.91,'Forecast width\n±0.045',size=8.55,color=BLUE,va='bottom')
    data=read('detector')
    rows=data['results']
    label(fig,.482,'F','A track percentile and a single-speed estimate',
          'T171  /  Signal-to-noise ratio at 15 µg, with mass range 12.82–16.44 µg shaded')
    ax=axes(fig,[.118,.092,.85,.283],r'Noise reduction, $10\log_{10}\xi$  (dB)')
    ax.set_yscale('log')
    ax.set(xlim=(35,110),ylim=(.0009,35),xticks=[35,45,55,65,75,85,95,105])
    ax.yaxis.set_major_locator(FixedLocator([.001,.01,.1,1,10]))
    ax.yaxis.set_major_formatter(FuncFormatter(lambda x,_:f'{x:g}'))
    ax.minorticks_off()
    ax.set_ylabel('Signal-to-noise ratio',labelpad=6)
    ax.axhline(10,color=GREY,lw=1.15,ls=(0,(2,2)))
    ax.text(36,13.95,'Threshold 10',fontsize=8.5,color=GREY)
    d=np.array(data['Qin_dB'])
    arr=np.array(data['Qin_bin_q10_per_microgram'])*15
    gas=rows['caption']['carney']
    s=gas['asymptote']/np.sqrt(1+10**((gas['equality_dB']-d)/5))
    for y,c,ls in [(arr,BLUE,'-'),(s,AMBER,'--')]:
        ax.fill_between(d,y*rows['cap']['mass_ug']/15,y*rows['corner']['mass_ug']/15,
                        color=c,alpha=.22,edgecolor='none')
        ax.plot(d,y,color=c,lw=2,ls=ls)
    for db,v,txt,point,c in [
        (data['db_at_90pct'],rows['caption']['Qin_bin_at_onset'],'90% of limit\n79.72 dB, 0.221',(57.,1.85),BLUE),
        (gas['equality_dB'],gas['snr_at_equality'],'Equal noise\n94.57 dB, 9.29',(71.,14.),AMBER)]:
        ax.plot(db,v,'o',color=c,mec='white',mew=.9,ms=7,zorder=6)
        ax.annotate(txt,xy=(db,v),xytext=point,ha='center',va='center',fontsize=8.55,color=c,
                    bbox=dict(facecolor='white',edgecolor='none',pad=1.15),
                    arrowprops=dict(arrowstyle='-',color=c,lw=1.1))
    ax.text(108.5,.087,'Array, 10th percentile',ha='right',color=BLUE,fontsize=8.6,weight='bold')
    ax.text(75,.00235,'Gas, 356 km/s',ha='right',color=AMBER,fontsize=8.6,weight='bold')
    save(fig,'sky_and_noise')

if __name__=='__main__':
    physical(); counts(); stiffness(); resampling(); sky_and_noise()
