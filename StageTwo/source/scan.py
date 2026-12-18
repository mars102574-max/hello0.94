import os,sys,subprocess,json,re
from pathlib import Path
from catalog import need,sha
from hp import store,restore
class Scan:
    """One long-lived lean --run program. The controller receives only completed pages."""
    def __init__(self,program,jobs,work):
        self.program=program.resolve()
        self.code=sha(program)
        self.jobs=jobs
        self.work=work.resolve()
        self.p=None
    def __enter__(self):return self
    def __exit__(self,t,v,tb):
        if self.p is not None:
            try:
                if self.p.poll() is None:
                    self.p.stdin.write('stop\n'); self.p.stdin.flush()
            except OSError:pass
            try:self.p.wait(timeout=30)
            except subprocess.TimeoutExpired:self.p.kill(); self.p.wait()
            if t is None:need(self.p.returncode==0,'Lean search process failed')
    def obtain(self,folder,request):
        if (folder/'page.json').exists():return restore(folder,request,self.code)
        if self.p is None:
            env={**os.environ,'DIRECT300_JOBS':str(self.jobs),'LEAN_NUM_THREADS':'1'}
            env.pop('LEAN_PATH',None)
            self.p=subprocess.Popen(['lean','-t','1','--run',str(self.program),'--pipe'],
                text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE,env=env,cwd=self.work)
        self.p.stdin.write(request+'\n')
        self.p.stdin.flush()
        line=self.p.stdout.readline()
        need(line.startswith('OK '),'search failed for '+request+' '+line[:250])
        return store(folder,request,line,self.code)
def paged(d,j):
    n=d['pages']; w=d['hi']-d['lo']
    return d['lo']+w*j//n
def validate(d,j,info):
    for p,v in [(j,info['lo']),(j+1,info['hi'])]:
        need(abs(paged(d,p)-v)<=(3 if 0<p<d['pages'] else 0),'page not in prescribed span')
    if j==0:need(info['prefix_lo']==d['nl'],'left rank')
    if j+1==d['pages']:need(info['prefix_hi']==d['nh'],'right rank')
    need(d['nl']<=info['prefix_lo']<=info['prefix_hi']<=d['nh'],'page rank outside slice')
