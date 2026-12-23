"""Offline replay of the numerical results from user-supplied spreadsheets.

The mathematical tests also run without any input files. The original workbooks
and the per-record output files are deliberately excluded from the distribution.
"""
from pathlib import Path
import argparse,os,sys,hashlib,subprocess,shutil

ROOT=Path(__file__).resolve().parent

def require(ok,why):
    if not ok:raise RuntimeError(why)

def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()

def manifest(path):
    pairs={}
    for line in path.read_text(encoding='utf-8').splitlines():
        h,name=line.split('  ',1)
        require(len(h)==64 and all(c in '0123456789abcdef' for c in h)
                and name not in pairs and not Path(name).is_absolute()
                and '..' not in Path(name).parts,'Bad entry in '+path.name)
        pairs[name]=h
    return pairs

def verify(path,h):
    require(path.is_file() and not path.is_symlink() and sha(path)==h,
            'Missing or unexpected input: '+str(path))

def main(a):
    root=a.new_dir.resolve()
    require(not root.exists() and not root.is_relative_to(ROOT),
            'Output must be a new directory outside this distribution')
    if a.inputs and a.math_only:raise ValueError('Do not combine --inputs with --math-only')
    if a.weights_only and not a.inputs:raise ValueError('Supply --inputs with --weights-only')
    if not a.inputs and not a.math_only:raise ValueError('Supply --inputs or --math-only')
    source=a.inputs.resolve() if a.inputs else None
    if source:require(not root.is_relative_to(source),'Keep outputs outside the input directory')
    ref=ROOT/'reference'
    expected=manifest(ref/'outputs.sha256')
    require(len(expected)==46,'Expected 46 result digests')
    files=manifest(ROOT/'input.sha256')
    require(set(files)=={'input/C2009.xlsx','input/C2015.xlsx','input/ITP_bodyweight_all_cohorts.xlsx'},
            'Incorrect input manifest')
    if a.weights_only:
        files={p:h for p,h in files.items()if 'bodyweight' in p}
        del expected['annual.csv']
    def preflight():
        if source:
            for k,h in files.items():verify(source/Path(k).name,h)
        for p in ref.iterdir():
            if p.name=='outputs.sha256':continue
            verify(p,manifest(ref/'outputs.sha256')[p.name])
    preflight()
    if not a.math_only:
        name=str(a.rscript) if a.rscript else 'Rscript'
        r=shutil.which(name)
        require(r is not None,'Supply --rscript /path/to/Rscript')
        r=str(Path(r).absolute())
    root.mkdir(parents=True,mode=0o700)
    checks=root/'checks';checks.mkdir()
    env={k:v for k,v in os.environ.items() if k not in ('PYTHONPATH','PYTHONHOME','R_PROFILE','R_ENVIRON','WLR_INPUTS','WLR_WEIGHTS_ONLY')}
    env.update(PYTHONNOUSERSITE='1',PYTHONDONTWRITEBYTECODE='1',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1')
    if source:env.update(WLR_INPUTS=str(source),WLR_WEIGHTS_ONLY='1' if a.weights_only else '0')
    def run(k,args):
        report=checks/(k+'.txt')
        with report.open('xb')as f:
            p=subprocess.run([str(x)for x in args],env=env,cwd=ROOT,stdout=f,stderr=subprocess.STDOUT)
        require(p.returncode==0,'Failed '+k+', see '+str(report))
        print(k,'OK',flush=True)
    def script(key,*args):
        run(key,[sys.executable,'-EsB',ROOT/'code'/(key+'.py'),*args])
    script('row_region')
    script('distance_control')
    script('small_designs')
    if a.sdk:run('lean',[sys.executable,'-ISB',ROOT/'formal/check.py',a.sdk.resolve(),root/'olean'])
    if a.math_only:
        print('PASS: synthetic geometry.', 'Lean verified.' if a.sdk else 'Lean skipped.',
              'No spreadsheet analyses requested.')
        return
    result=root/'results';result.mkdir(mode=0o700)
    for name in ['source','pairs','experiments','exact_tables','audit_certificates','figures',
                 'certify','realize','adversary','stress','challenge','within','regularity',
                 'response','subgroups','subgroup_projection','aggregation','summary_distance',
                 'order_audit','check_rows','check_distance']:
        script(name,result)
    for k in ['projection','screen']:
        run(k+'R',[r,'--vanilla',ROOT/'code'/(k+'.R'),source,result])
    got={f.name:sha(f)for f in result.iterdir()}
    diff=sorted(f for f in set(got)|set(expected) if got.get(f)!=expected.get(f))
    require(not diff,'Output differs from the reference digest: '+', '.join(diff))
    preflight()
    print('RESULTS',len(got),'files byte-identical to the reference',flush=True)
    print('PASS: Python and R.', 'Annual cross-check skipped.' if a.weights_only else 'Annual files verified.',
          'Lean verified.' if a.sdk else 'Lean skipped.')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python without -O')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--inputs',type=Path,help='external directory containing the specified original XLSX files')
    p.add_argument('--weights-only',action='store_true',help='skip the separate 11-field provenance comparison')
    p.add_argument('--math-only',action='store_true',help='run the small finite geometry tests without any XLSX')
    p.add_argument('--sdk',type=Path,help='also replay all 18 Lean 4.33.1 modules')
    p.add_argument('--rscript',type=Path,help='path to Rscript, if not on PATH')
    p.add_argument('new_dir',type=Path)
    main(p.parse_args())
