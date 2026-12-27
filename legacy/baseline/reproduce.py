"""One-command re-run. Writes in the extracted study's own data, output, figures."""
from pathlib import Path
import subprocess
import sys
import os
ROOT=Path(__file__).resolve().parent
def run():
    env=dict(os.environ,OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1',OMP_NUM_THREADS='1',BLIS_NUM_THREADS='1')
    for script in ('run','summarize','scale','mixing','constant','figures','audit'):
        print(f'Running {script}.py',flush=True)
        subprocess.run([sys.executable,str(ROOT/'code'/f'{script}.py')],check=True,cwd=ROOT,env=env)
if __name__=='__main__': run()
