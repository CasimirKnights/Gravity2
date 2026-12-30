"""Read-only cross-checks for the Gravity 2 audit. No network, account or device use.
Run beside the results with Python 3.9+ and Poppler utilities on PATH.
The optional --lean-root argument checks each external Lean source hash as well.
"""
import argparse
from collections import Counter
import csv
import hashlib
import json
import math
from pathlib import Path
import re
import subprocess
import zlib

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
C=ROOT/'ym_closure_20261213'
SNAP=HERE/'manifest.json'
if not __debug__: raise SystemExit('Run without -O so all checks remain enabled.')

def load(stem):
    return json.loads((HERE/(stem+'.json')).read_text())

def table(stem):
    with (HERE/(stem+'.csv')).open(newline='') as src:
        return list(csv.DictReader(src))

def digest(path):
    h=hashlib.sha256()
    with path.open('rb') as f:
        for piece in iter(lambda:f.read(1024**2),b''):h.update(piece)
    return h.hexdigest()

def near(x,y,tol=1e-12):
    assert abs(x-y)<=tol,(x,y,tol)

def pinned(base,items):
    bad=[]
    for name,h in items.items():
        path=(base/name).resolve()
        if not path.is_relative_to(base) or not path.is_file() or digest(path)!=h:
            bad.append(name)
    assert not bad,('Missing or changed files',bad)

def publication():
    p=load('publication')
    names=[]
    for k,v in p['documents'].items():
        assert v['layout_text_identical'] and v['words_identical'] and v['pixel_match']
        assert len(v['differing_pixels_by_page'])==v['pages'][0] and not any(v['differing_pixels_by_page'])
        body=(HERE.parent/(k+'.tex')).read_text()
        labels=re.findall(r'\\includegraphics(?:\[[^]]*\])?\{([^}]+)\}',body)
        assert labels==v['figure_order']
        names+=labels
    assert sum(t['pages'][0] for t in p['documents'].values())==25 and p['dpi']==108
    assert len(names)==len(set(names))==12
    assert set(names)=={f.stem for f in (HERE.parent/'figures').glob('*.pdf')}==set(p['figures'])
    assert all(v['words_identical'] and v['pages']==[1,1] for v in p['figures'].values())
    for name in names[:5]:
        v=p['figures'][name]
        assert max(abs(a-b) for a,b in zip(*v['dimensions_height_width'][0]))<=2
        assert v.get('max_path_error_points',0)==0 and not v.get('max_marker_error_points')
    assert all(p['figures'][n]['pixel_match'] for n in names[5:])
    assert sum(v.get('identical_embedded_images',0) for v in p['figures'].values())==5
    print('Publication     25 pages, 12 figure names, 7 pixel matches, 5 plot/array checks')

def compare(got,want,path):
    if isinstance(want,dict):
        assert got.keys()==want.keys(),path
        return sum(compare(got[k],v,path+' / '+k) for k,v in want.items() if k!='runtime_seconds')
    if isinstance(want,list):
        assert len(got)==len(want),path
        return sum(compare(a,b,path+' / '+str(i)) for i,(a,b) in enumerate(zip(got,want)))
    assert got==want,path
    return 1

def vertex():
    runs=load('vertex_modern')
    f,=C.glob('ym192_*_results.json')
    reference=json.loads(f.read_text())
    n=0
    for t in ('test_4a','test_4b','test_4c'):
        r,=[v for k,v in reference.items() if k.startswith(t)]
        a,=[v for k,v in runs.items() if k.startswith('run_'+t)]
        n+=compare(a,r,t)
    assert n==276,n
    assert [r['success'] for r in runs['pullback']['optimizer']]==[True,False,True]
    old=load('vertex')['run_test_4a_cutoff_universality']
    assert old['assertion_at_line']==297 and 1e-13<old['kd_h4_sq_diff']<1.01e-13
    assert old['relative_difference']<6.1e-17
    for flag in ('half','extended'):
        v=load('vertex_'+flag)
        assert len(v['schur_check']['rung16_SM_content']['rows'])>=6
    print('YM192           276 non-timing values agree. One TT optimizer flag and the older 4A stop are recorded.')

def geometry():
    s=load('structure')
    p=load('planes')
    assert p['codes']['all_eight_subsets_same_X']==6435
    for key,dx in (('fano',3),('rm15',7)):
        r=p['codes'][key]
        assert (r['logical_qubits'],r['d_X'],r['d_Z'])==(1,dx,3)
    for k,total in zip('3456',(1,15,155,1395)):
        r=s['planes'][k]
        assert r['planes']==r['whole']+r['torn']==total and r['checked_lifts']==8*total
        assert p['markings'][str(1<<int(k))]['planes_by_broken_pair_count'].get('12',0)==r['torn']
        assert 24*r['torn']==s['ordered_support_zero_products'][k]
    assert load('spin')['all_270_commutators_max']==0
    sel=load('selection')
    assert sel['native']['shape']==[24,9,175,6,6]
    assert sel['native']['average']['frobenius']['wick_H_imag_above_1e_minus_9']==1575
    assert sel['horizon']['rank_on_horizon']==6 and sel['horizon']['signed_balance_exact']
    m=load('model')
    near(m['stasis']['det_filled'],1/729)
    assert m['stasis']['min_det_on_1001_sample_interpolation']>0
    f=m['gr']['figure6']; c=m['gr']['closures']
    near(2*f['printed_curve_peak_N'],f['corrected_peak_N'])
    near(f['corrected_peak_N'],c['cap']['N_star'])
    near(c['cap']['x_at_star'],3*math.pi/8)
    t=load('stiffness')
    assert t['conformal_rows']==840 and t['vs_T183']['160']['max_abs_count_error']<1.8e-12
    assert len(t['n3_intervals_for_y2_0_to_1'])==48
    for key in ('cap','area','corner'):
        near(t['targets'][key]['Nstar'],c[key]['N_star'])
        assert c[key]['count_within_1e_minus_10']==0
        assert not any(r['h']==8 for r in t['targets'][key]['closed_intervals'])
    w=load('window')
    near(w['N_required'],c['cap']['N_star'])
    assert all(t['required_Y']<0 for t in w['available'].values())
    assert all(abs(t['delta_N_order_112'])<1e-12 for t in w['tuned_continuous_window'].values())
    assert abs(w['delta_g3'])<1e-12
    wall=load('wall')
    near(wall['R'],c['area']['R_over_a'])
    near(wall['omega']*2,m['mu_wall'])
    assert sum(len(z['sweep']) for z in wall['reg_examples'])==19
    assert max(z['max_abs_vs_saved'] for z in wall['reg_examples'])<5e-5
    triad=m['cavities']['L']
    assert (triad['links'],triad['nullity'],triad['index_1based']['positive'])==(26,5,13)
    near(triad['nearest_tone']-3*m['mu_wall'],triad['detuning'])
    print('Model           4 plane enumerations, 1,575 matrices, 840 counts, 3 mass choices, cavity and wall checks')

def order_bounds():
    g=load('batch_order')
    s=list(g['settings'].values())
    assert len(s)==6 and all(len(t['X'])==len(t['P'])==64 for t in s)
    assert max(t['all_steps_upper'] for t in s[:4])<4.071
    assert [t['crossing_by'] for t in s]==[None]*4+[55,51]
    assert [t['crossing_no_earlier_than'] for t in s]==[None]*4+[9,8]
    assert s[4]['N64_lower']>158.86 and s[5]['N64_lower']>436.50
    for k,c in zip(s,load('clock')['settings']):
        assert all(lo<=v<=hi for lo,v,hi in zip(k['prefix_clock_lower'],c['N_path'],k['max_prefix_clock_upper']))
    assert g['same_vacuum_counts_regrouped'][-1]['U_low']>426
    print('Batch order     All alignments of fixed batches and an alternative vacuum partition')

def outcomes():
    d=load('hardware')
    jobs=table('jobs')
    b=Counter()
    for row in jobs:
        b[row['backend']]+=int(row['shots'])
    ledger=d['ledger']
    assert b==ledger['by_backend'] and sum(b.values())==ledger['shots']==4306944
    assert len(jobs)==len(set(r['job'] for r in jobs))==ledger['jobs']==28
    assert set(int(r['run']) for r in jobs)==set(range(1,24))
    assert sum(int(r['shots']) for r in jobs if int(r['run']) in (6,10,12,16,21,23))==ledger['companion_test_jobs']==1181696
    r=d['merger']['c1_K3_three_cells_L_triad_IGNITES']
    assert (r['emitted'],r['kept'],r['n'])==(4069,4170,6144)
    near(r['conditional'],4069/4170)
    near(r['all_shots'],4069/6144)
    near(d['chsh']['b1_mirror_on']['S'],2.3759765625)
    q=load('pumps')
    assert (q['bound']['mixed'],q['bound']['pure'])==('1/2','31/48')
    assert len(q['modes'])==6
    for tag,x in q['modes'].items():
        measurement,=[r for k,r in d['occupations'].items() if k.startswith(tag+'_')]
        near(x['raw_drain']['mean'],measurement['mean'])
        near(x['raw_drain']['se'],measurement['shot_se'])
        if tag!='R6':near(x['mean_drain'],.5+x['y']/8)
    a=load('clock')
    near(a['threshold_dB'],10*math.log10(4))
    assert len(a['settings'])==6 and all(len(v['N_path'])==64 and min(v['N_path'])>0 for v in a['settings'])
    assert a['max_abs_archive_difference']<5e-5
    magic=load('magic')
    near(magic['ideal'],load('structure')['magic_by_phase_multiplier']['1']['M2'])
    for name,printed,mode in [('Marrakesh',1.875,'floor_subtracted_ratio'),('Fez',1.86,'CZ_powered_ratio')]:
        near(magic[name]['estimates'][mode],printed,.0005)
    assert load('mitigation')['max_vs_published_percent']<.005
    bins=load('resample')['by_stratum']
    assert bins['mid']['count']['point']==21 and bins['combined']['count']['point']==104
    assert bins['mid']['boost']['point']<bins['mid']['ZNE']['point']
    assert bins['combined']['boost']['point']>bins['combined']['ZNE']['point']
    print('Outcomes        28 jobs, 4,306,944 shots, 384 clocks, transfer, CHSH, calibration and pooled errors')

def frames():
    d=load('frame_test')
    for name,n in [('mean',1575),('as_rounded_mean',1575),('each_chain',37800),('leave_one_out',37800)]:
        t=d[name]
        assert t['n']==t['trace_positive']==t['centered_cubic_positive']==n
        assert t['centered_cubic_zero']==0
        if n==1575:assert t['above_0449']==1575
    assert d['zero_mixed_and_shear_controls']
    assert d['metric_only']['local_flattened_metric_max_error']<1.e-13
    assert d['metric_only']['local_continued_covariance_imag_fraction']['min']>.35
    print('Frames          Exact centered cubic, stored entries, means, omissions and metric-only control')
    t=load('transport')
    assert t['chain_pairs']==24 and t['draws']==512 and t['burn']==256 and t['thin']==4
    assert t['fixed_indices']==list(range(150,175,4))
    for v in [t['cubic_baseline'],t['cubic_measure']]+[r['cubic_updated'] for r in t['versions'].values()]:
        assert v['projected_mean']['n']==v['projected_mean']['centered_cubic_positive']==1575
    for key,expected in [('b02_stasis',.2966653),('b02_ramp',.2968248),
                         ('b11m33_stasis',.2923193),('b11m33_ramp',.2715056)]:
        row=t['versions'][key]
        assert row['algebraic_selector_error_max']<3e-15
        assert len(row['cells'])==9
        near(row['joint']['alpha'],expected,1.e-7)
        assert row['joint']['alpha_paired_jackknife_se']<.002
        assert .722<row['joint']['relative_mismatch_to_change']<.765
    print('Transport       Four paired SU(3) tests, 120 chains and 9,450 projected mean cubic signs')

def balance():
    j=load('balance')
    assert max(j['archive_agreement'].values())<5.e-7
    assert j['envelope']['stress']<2.e-13 and j['envelope']['gradient']['0.0001']<1.e-9
    assert j['prescribed_clock']['l2_relative']>7 and j['prescribed_clock']['relative']<1.e-11
    assert j['perturbed_eigenfunction']['relative']>.9 and j['perturbed_eigenfunction']['identity_error']<1.e-13
    rec={v['round']:v for v in j['independent']}
    near(rec[12]['clock_relative'],.008150710446,1.e-9)
    assert rec[48]['clock_relative']<1.e-9
    assert j['mesh'][-1]['plate']>3*j['mesh'][1]['plate']
    assert max(v['relative_cancellation'] for v in j['mesh'])<1.e-10
    print('Force balance   Matrix derivative, projected residual, control clock and seven meshes')

def junction():
    j=load('junction')
    m=load('model')['gr']['closures']
    near(j['C_threshold'],.8437418926294156)
    assert j['derivatives']['tracefree_GM_over_R']=='4/9'
    for key,d,k in [('area',24,0),('corner',56,12)]:
        h=j[key]
        assert h['positive_ordinary_rest']==m[key]['ordinary_exterior_rows']
        assert h['satisfy_static_DEC']==d and h['admit_causal_slope']==len(h['candidates'])==k
        assert all(t['critical_dp_dsigma']<1 and t['C']<j['C_threshold'] for t in h['candidates'])
        near(h['Nstar'],m[key]['N_star'])
    assert all(v['redshifted_below_ADM']==56 for v in j['area']['energy_comparison'].values())
    near(j['cap']['paper']['mass_ug'],m['cap']['mass_ug'])
    near(j['cap']['keep_proper_volume']['proper_volume_over_a3'],8.)
    b=json.loads(next(C.glob('ym156_*_results.json')).read_text())['part2_complete_evaporation_audit']
    gaps=b['2_single_sealed_cell_all_sector_internal_gaps']
    for label,field in [('Dirac','dirac_single_fermion_at_Rarea_hbar_c_over_a'),
                        ('Maxwell','gauge_boson_lowest_tone_arccosh3'),
                        ('quadrupole','graviton_l2_cavity_at_Rarea_hbar_c_over_a')]:
        near(j['modes']['proper_gap_a'][label],gaps[field],.0000005)
    life=b['3_two_cell_collision_vs_single_cell_tunneling']
    near(j['lifetime']['required_log'],life['required_2SE_over_hbar_for_13p8_Gyr_survival'],.00005)
    near(j['lifetime']['area_log'],life['bare_Euclidean_bounce_2SE_area_wall'],.00005)
    near(j['lifetime']['cap_log'],life['bare_Euclidean_bounce_2SE_3sphere_ball'],.00005)
    print('Junction        Shell slopes, proper volumes, redshifted gaps and action substitution')

def detector():
    d=load('detector')
    a=d['track_stats']
    assert (a['accepted'],a['proposals'])==(1200,1899)
    assert len(d['Qin_dB'])==len(d['Qin_bin_q10_per_microgram'])==76
    near(d['db_at_90pct'],79.721836,.000001)
    r=d['results']
    near(r['caption']['Qin_bin_at_79_7'],.220885,.000001)
    near(r['caption']['carney']['snr_at_94_6'],9.321,.0005)
    near(r['earlier']['Qin_bin_q10_limit'],.287097,.000001)
    near(r['planck']['mean_square_upper_bound'],1.226976,.000001)
    near(r['planck']['point_simpler_upper_bound'],.244258,.000001)
    for x in r.values():
        assert x['count_ge_10']==0 and x['count_ge_10_point']>0
        assert x['max_snr']<3.05
        assert x['prob_ge10_upper_bound']<x['point_prob_ge10_upper_bound']<=x['point_simpler_upper_bound']
        near(x['mean_square_snr'],x['mean_square_upper_bound'],x['mean_square_se'])
        near(x['Qin_bin_at_onset'],.9*x['Qin_bin_q10_limit'])
        near(x['Qin_bin_q10_limit']/x['direct_q10_limit'],1.,.003)
        near(x['carney']['snr_at_equality']*2**.5,x['carney']['asymptote'])
    print('Detector        1,200 tracks, six masses, two sensor models and two population bounds')
    k=load('sensor_bounds')
    assert k['number']==10**6 and k['minimum_projected_area_m2']==25 and k['readout_axes']==3
    near(k['max_multiplier_sphere_bound'],1.17297,1e-6)
    vals=k['response']['planck']['trial_bounds']
    for record,pq in zip(vals.values(),[.221395,.294918,.442256,.760447]):
        near(record['point_at_80dB'],pq,1e-6)
        assert record['solid_sphere']<record['density_limited']<record['point_at_80dB']<.90
    for name,m in k['response'].items():
        assert m['max_relative_integral_error']<1e-10
        near(m['mass_ug'],r[name]['mass_ug'],1e-10)
        for key,row in m['trial_bounds'].items():
            near(row['solid_sphere'],r[name]['prob_ge10_upper_bound']*1.5*4.8*
                 row['inverse_speed']*d['mean_speed'])
            near(row['density_limited'],row['solid_sphere']*1.25)
    print('Calibration     Five masses, four speed laws, two extended sensors and a point test')

def observations():
    f=load('flavour')
    near(f['masses']['models']['C5']['rms_pct'],1.42,.0005)
    mix=f['mixing']
    omega,ratio=load('phase')['programmed']
    near(omega,mix['omega']);near(ratio,mix['encoded_ratio'])
    p=load('observations')['BAO']
    near(p['ym204']['chi2'],10.63046,1e-5)
    near(p['T79_free_h']['chi2'],37.4363,.0001)
    t=load('ledger')
    assert t['checklist']['total']==sum(t['checklist']['counts'].values())==161
    assert t['checklist']['counts']['MIXED']==2
    assert len(t['scores']['4']['retained'])==13
    near(t['scores']['4']['combined']['B'],104.27,.005)
    near(t['scores']['10']['combined']['A'],135.80,.005)
    print('Interpretation  Mass inputs, phase targets, two BAO fits, checklist and score endpoints')

def box_bound():
    from box import SRC
    from fractions import Fraction as Q
    b=load('box')
    assert b['ym206_sha256']==digest(SRC)
    for stem,desired in [('original',False),('pair_bound',True)]:
        r=b[stem]
        lo,hi=map(Q,r['positive_fixed_point_bracket'])
        assert hi-lo==Q(1,10**14) and (lo>Q('.01468'))==desired
        assert r['contracts_at_0p014675'] and r['contracts_at_0p01468']==desired
        f,g=map(Q,r['ratio_F_over_x_at_0p01468'])
        assert f<g and ((g<1) if desired else (f>1))
    c=b['four_axis_certificate']
    assert Q(c['ratio_coefficient_exact'])==Q(3697661,3699000)
    assert len(c['steps'])==4 and c['steps'][-1]['accumulated']==c['final_coefficient']==.014790644
    assert c['x_max']==.01468 and c['upper_first_input']==.014796
    print('Box bound       Original and strengthened thresholds, including the rounded endpoint')

def proofs(location):
    l=load('lean_checks')
    s=l['summary']
    assert s['totals']==dict(modules=121,all_thmInfo=2632,Realization_root=2589,YM194_filter=1636,Nine_module_all=13)
    assert s['dependencies']['Nine_module_all']=='#[]'
    assert set(s['dependencies']['all_thmInfo'][2:-1].split(', '))=={'Classical.choice','propext','Quot.sound'}
    assert not s['flagged_source_files'] and s['lexical_theorem_lemma_matches']==1286
    assert len(l['modules'])==121 and sum(m['thmInfo'] for m in l['modules'].values())==2632
    notes=[r for m in l['modules'].values() for r in m.get('warning_records',[])]
    assert s['warnings']==len(notes)==sum(m['warnings'] for m in l['modules'].values())
    assert s['warning_categories']==Counter(r['category'] for r in notes)
    assert all(len(m.get('warning_records',[]))==m['warnings'] for m in l['modules'].values())
    from proof_map import references,headings,rejection
    with (HERE/'lean_inventory.tsv').open(newline='') as f:
        rows=list(csv.DictReader(f,delimiter='\t'))
    assert len(rows)==len({v['qualified_name'] for v in rows})==s['inventory']['count']==2632
    assert Counter(v['module'] for v in rows)==Counter({m:i['thmInfo'] for m,i in l['modules'].items() if i['thmInfo']})
    assert Counter(v['inline_attribute'] for v in rows if v['inline_attribute'])=={'@[simp]':25}
    assert sum(int(t['YM194_source']) for t in rows)==1286
    assert sum(int(t['YM194_compiled']) for t in rows)==1636
    assert sum(bool(t['source_line']) for t in rows)==1311
    assert sum(bool(t['source_line']) and t['YM194_compiled']=='1' for t in rows)==1307
    assert all(t['excluded_by']==rejection(t['qualified_name']) for t in rows)
    assert s['inventory']['filtered_without_heading']==329
    assert s['inventory']['exclusions']=={'namespace':43,'._proof_':953}
    index={t['qualified_name']:t for t in rows}
    labels=table('lean_references')
    assert list(references())==[(s['paper_line'],s['printed_label']) for s in labels]
    assert len(labels)==77 and len(set(s['qualified_name'] for s in labels if s['qualified_name']))==64
    for t in labels:
        if t['kind'] in ('theorem','lemma'):
            entry=index[t['qualified_name']]
            assert t['line']==entry['source_line']
            assert t['relative_to_cascade_lift_realization']==entry['module'].replace('.','/')+'.lean'
    if location:
        d=location.resolve()
        pinned(d,{m.replace('.','/')+'.lean':r['sha256'] for m,r in l['modules'].items()})
        assert (d/'lean-toolchain').read_text().strip()==s['toolchain']
        for m,v in l['modules'].items():
            if not v['warnings']:continue
            n=len((d/(m.replace('.','/')+'.lean')).read_text().splitlines())
            assert all(1<=t['line']<=n for t in v['warning_records'])
        heads={(m,str(i)):(kind,key,attr) for m in l['modules']
               for i,kind,key,attr in headings(d/(m.replace('.','/')+'.lean'))}
        for t in rows:
            if t['source_line']:
                kind,key,attr=heads.pop((t['module'],t['source_line']))
                assert t['source_kind']==kind and t['inline_attribute']==attr
                assert t['qualified_name'].endswith('.'+key)
        assert not heads
    print('Lean            121 modules, 1,311 source headings, 77 printed labels, 64 named declarations.'+
          (' External sources match.' if location else ' Source hash check needs --lean-root.'))
    from review_proofs import CHECKS,ALLOWED
    reviews=load('review_proofs')
    assert reviews['project_modules']==121 and reviews['toolchain']==s['toolchain']
    assert reviews['project_results_sha256']==digest(HERE/'lean_checks.json')
    assert set(reviews['audit'])==set(CHECKS)
    for name,report in reviews['audit'].items():
        assert report['sha256']==digest(HERE/name)
        assert report['command']==['lean','-t2','-DautoImplicit=false',name]
        namespace={'ClockAudit.lean':'Clock.', 'FrameAudit.lean':'Frame.', 'BoxAudit.lean':'Box.',
                   'BoundaryAudit.lean':''}[name]
        source=(HERE/name).read_text()
        printed=[namespace+t for t in re.findall(r'^#print axioms (\w+)$',source,re.M)]
        public=[namespace+t for t in re.findall(r'^theorem (\w+) ',source,re.M)]
        assert printed==CHECKS[name]==list(report['dependencies'])
        assert set(printed)==set(public)
        assert all(set(ds)<=ALLOWED for ds in report['dependencies'].values())
    assert sum(map(len,CHECKS.values()))==41
    print('Audit proofs    41 public results, distinct from the project inventory')

def recorded_runs():
    r=load('runs')
    lean=r['lean']
    times=lean['project_module_seconds']
    assert list(times)==list(load('lean_checks')['modules']) and all(x>0 for x in times.values())
    assert lean['version']==load('review_proofs')['version']
    assert round(sum(times.values()),1)==lean['sum_module_seconds']
    assert lean['query_sha256']==digest(HERE/'inspect.lean')
    assert lean['installed_inspection_sha256']==lean['fresh_inspection_sha256']
    assert not lean['changed_project_sources']
    reports=r['replay']
    assert reports['ledger_sha256']==digest(HERE/'jobs.csv')
    pinned(HERE,reports['diagnostic_png_sha256'])
    assert len(reports['diagnostic_png_sha256'])==5
    def fields(item):
        if isinstance(item,list):return sum(fields(v) for v in item)
        if isinstance(item,dict):return sum(fields(v) for k,v in item.items() if k!='runtime_seconds')
        return 1
    from replay import STANDARD
    keys={k:k for k in STANDARD}
    keys.update({'vertex':'vertex','vertex --modern':'vertex_modern',
                 'vertex --extend':'vertex_extended','vertex --extend --half':'vertex_half',
                 'response':'response','publication':'publication'})
    counts={k:fields(load(stem)) for k,stem in keys.items()}
    assert counts==reports['matched_non_timing_leaves'] and sum(counts.values())==reports['total']
    print('Run records    ',len(times),'module timings and',reports['total'],'non-timing values in',len(keys),'results')

def input_updates(manifest):
    u=load('input_updates')
    assert set(u)=={'EXPERIMENTS.md','realization_lean_log.md'}
    for path,changes in u.items():
        assert changes['current']==manifest['inputs'][path]!=changes['previous']
    record=u['realization_lean_log.md']
    lines=(ROOT/'realization_lean_log.md').read_bytes().splitlines(keepends=True)
    first=record['previous_lines']
    assert first==33033 and len(lines)==first+record['appended_lines']
    assert hashlib.sha256(b''.join(lines[:first])).hexdigest()==record['previous']
    current=(ROOT/'EXPERIMENTS.md').read_bytes()
    part=current.split(b'## PART 2.',1)[0]
    assert hashlib.sha256(part).hexdigest()==u['EXPERIMENTS.md']['current_part_one_sha256']
    # Reconstruct the earlier index in memory. Its first part, used for
    # device checks, was outside all three edits in parts 4 and 5.
    prefix,rest=current.split(b'## PART 4.',1)
    rest,n=re.subn(rb'(?m)^- line 33035:[^\n]*\n(?:  [^\n]*\n)+',b'',rest)
    assert n==1 and rest.count(b'line 33133.')==rest.count(b'510 entries')==1
    before=prefix+b'## PART 4.'+rest.replace(b'line 33133.',b'line 33033.').replace(b'510 entries',b'509 entries')
    assert hashlib.sha256(before).hexdigest()==u['EXPERIMENTS.md']['previous']
    print('Input updates   Both prior versions reconstructed. Job register and cited log passages unchanged.')

def pdf_targets(pdf):
    # This XeTeX template writes file references to PDFs as GoToR actions.
    # Poppler's -url list covers URI actions only. Also inspect the object
    # streams for the GoToR paths, including the figures and companion report.
    body=pdf.read_bytes()
    paths=set(re.findall(rb'/S\s*/GoToR\s*/F\s*\(([^)]+)\)',body))
    for stream in re.finditer(rb'\bstream\r?\n',body):
        try:part=zlib.decompress(body[stream.end():])
        except zlib.error:continue
        paths.update(re.findall(rb'/S\s*/GoToR\s*/F\s*\(([^)]+)\)',part))
    return {p.decode() for p in paths}

def documents():
    readme=(HERE/'README.md').read_text()
    for a in set(re.findall(r'\]\(([^)\s]+)\)',readme+'\n'+(HERE/'BOX.md').read_text())):
        if not a.startswith('https://'):assert (HERE/a.split('#',1)[0]).exists(),a
    for out,files,extra in (('Gravity_2_Audit',['REPORT','THRESHOLD'],2),('Revision_Checklist',['FIXES'],0)):
        src=[(HERE/(s+'.md')).read_text() for s in files]
        n=src[0].count('\n# ')+1+extra
        pdf=HERE/(out+'.pdf')
        pages=subprocess.check_output(['pdftotext','-layout',str(pdf),'-']).decode().rstrip('\f').split('\f')
        assert len(pages)==n and all(len(p.split())>120 and '\ufffd' not in p for p in pages)
        if out=='Gravity_2_Audit':
            heads=re.findall(r'^# (\d+[A-Z]?)  / ',src[0],re.M)
            assert heads
            for i,h in enumerate(re.findall(r'^# (.*)$',src[0],re.M)):
                part=re.match(r'(\d+[A-Z]?)  / ',h)
                if part:assert re.search(r'^\s*'+part[1]+r'\s*/',pages[i],re.M),part[1]
        links=set(re.findall(r'\]\(([^)\s]+)\)','\n'.join(src)))
        for a in links:
            if a.startswith('https://'):continue
            assert (HERE/a.split('#',1)[0]).exists(),a
        assert pdf_targets(pdf)=={s for s in links if s.endswith('.pdf')},pdf_targets(pdf)
        annotations=subprocess.check_output(['pdfinfo','-url',str(pdf)]).decode()
        for name in [a for a in links if not a.endswith(('.png','.pdf'))]:
            assert name in annotations,name
        if out=='Gravity_2_Audit':
            nav=re.findall(r'\[(\d+)–(\d+)\]\(Gravity_2_Audit\.pdf#page=(\d+)\)',readme)
            assert nav and all(a==c for a,b,c in nav)
            assert [i for a,b,c in nav for i in range(int(a),int(b)+1)]==list(range(1,n+1))
        print(f'Document        {out}.pdf, {len(pages)} pages, {len(links)} distinct links')
    from reader import check
    rc=check(HERE/'Reading_Copy.pdf',verbose=False)
    assert rc==load('reader') and rc['pdf_links']==125
    assert not any(p['differing_rgb_bytes'] for p in rc['pages'])
    print('Reading copy    25 manuscript panels at 108 dpi, 75 review notes, 125 links')
    from collection import NAME,check as check_collection
    assembled=check_collection(HERE/NAME)
    assert assembled==load('collection')
    assert all(str(assembled[k])+' '+label in readme for k,label in
               [('pages','page renders'),('bookmarks','bookmarks'),('internal_links','internal links'),
                ('web_links','link annotations')])
    web=re.findall(r'https://\S+',subprocess.check_output(['pdfinfo','-url',str(HERE/NAME)]).decode())
    assert len(web)==assembled['web_links']
    assert set(web)==set(re.findall(r'\]\((https://[^)\s]+)\)',(HERE/'REPORT.md').read_text()))
    assert str(len(set(web)))+' distinct web destinations' in readme
    print('Portable PDF   ',assembled['pages'],'pages,',assembled['bookmarks'],'bookmarks,',
          assembled['internal_links'],'internal links,',assembled['web_links'],'research links')

def main():
    opt=argparse.ArgumentParser(description=__doc__)
    opt.add_argument('--lean-root',type=Path)
    opt.add_argument('--package',action='store_true',help='also require byte-identical audit files')
    args=opt.parse_args()
    manifest=load('manifest')
    pinned(ROOT,manifest['inputs'])
    input_updates(manifest)
    for name,h in load('publication')['inputs_sha256'].items():assert manifest['inputs'][name]==h
    for row in table('jobs'):assert manifest['inputs'][row['path']]==row['sha256']
    print('Inputs         ',len(manifest['inputs']),'files match the pinned hashes')
    if args.package:
        pinned(HERE,manifest['audit'])
        relevant={'.py','.md','.tex','.lean','.csv','.tsv','.json','.pdf','.png'}
        assert set(manifest['audit'])=={p.name for p in HERE.iterdir()
            if p.is_file() and p.suffix in relevant and p!=SNAP}
        print('Package        ',len(manifest['audit']),'audit files match the pinned hashes')
    publication()
    geometry()
    frames()
    balance()
    junction()
    vertex()
    outcomes()
    order_bounds()
    detector()
    observations()
    box_bound()
    proofs(args.lean_root)
    recorded_runs()
    documents()
    print('Checks passed.')

if __name__=='__main__':main()
