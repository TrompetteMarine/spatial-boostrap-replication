"""Run from any directory. Rebuilds the current study or checks the supplied outputs."""
import argparse,hashlib,os,subprocess,sys
from pathlib import Path
from time import monotonic
ROOT = Path(__file__).resolve().parent
env = dict(os.environ,OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1',OMP_NUM_THREADS='1',
           BLIS_NUM_THREADS='1',MPLBACKEND='Agg',PYTHONDONTWRITEBYTECODE='1')
def verify():
    for line in (ROOT/'SHA256DATA').read_text().splitlines():
        h,name = line.split('  ',1)
        if hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=h:
            raise ValueError('File changed: '+name)
    print('PASS frozen input digests',flush=True)

def main():
    if not __debug__: raise RuntimeError('Use Python with assertions enabled')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true',help='Test archived results only')
    parser.add_argument('--legacy',action='store_true',help='Also rerun all prior experiments')
    args=parser.parse_args()
    start=monotonic()
    verify()
    dst=ROOT/'results'/'independent'
    dst.mkdir(parents=True,exist_ok=True)
    def run(file,cwd=ROOT):
        print('Running',file,flush=True)
        subprocess.run([sys.executable,'-B',str(ROOT/file)],check=True,env=env,cwd=cwd)
    if not args.check:
        for name in ['gaussian','history','irregular','figures','report']:
            run('src/'+name+'.py')
    run('tests/checks.py')
    run('tests/independent.py',dst)
    if args.legacy:
        run('legacy/run.py')
    print('PASS in %.1f seconds'%(monotonic()-start))

if __name__=='__main__':
    main()
