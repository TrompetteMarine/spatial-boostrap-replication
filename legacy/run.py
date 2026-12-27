"""Optional reproduction of the complete older simulation suites, in their own tree."""
import os,subprocess,sys
from pathlib import Path
here = Path(__file__).resolve().parent
env = dict(os.environ,OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1',OMP_NUM_THREADS='1',
           BLIS_NUM_THREADS='1',MPLBACKEND='Agg',PYTHONDONTWRITEBYTECODE='1')
(here/'manuscript').mkdir(exist_ok=True)
tasks = {'spatial':['field','stress','figures'],
         'baseline':['reproduce'],
         'groups':['study','audit_extra','matrix_audit','figure','tables']}
for group in sys.argv[1:] or tasks:
    for name in tasks[group]:
        print(group, name, flush=True)
        subprocess.run([sys.executable,name+'.py'],cwd=here/group,env=env,check=True)

