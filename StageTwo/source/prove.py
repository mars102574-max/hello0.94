import os,sys,subprocess,json,time,hashlib,concurrent.futures as cf,re
from pathlib import Path
import threading
lock=threading.Lock()
processes={}
def limit():
    try:
        with lock:
            rss=0
            for pid in processes:
                try:
                    for l in Path('/proc',str(pid),'status').read_text().splitlines():
                        if l.startswith('VmRSS:'):rss+=int(l.split()[1]);break
                except (OSError,ProcessLookupError):pass
            mem=next(int(l.split()[1]) for l in Path('/proc/meminfo').read_text().splitlines() if l.startswith('MemAvailable:'))
            if rss>11*2**20 or mem<640*1024:
                for proc in list(processes.values()):
                    if proc.poll() is None:proc.kill()
                raise MemoryError('Memory guard. Resume with --jobs 4.')
    except FileNotFoundError:pass
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def build(mod,src,lib,logdir,key,env=None):
    a=mod.replace('.','/')
    s=src/(a+'.lean')
    obj=lib/(a+'.olean');obj.parent.mkdir(parents=True,exist_ok=True)
    log=logdir/(mod+'.log')
    stat=log.with_suffix('.done')
    stamp=sha(s)+' '+key
    if obj.exists() and stat.exists() and log.exists() and stat.read_text()==stamp+' '+sha(obj)+' '+sha(log):
        return
    stat.unlink(missing_ok=True)
    print(time.strftime('%T'),'BUILD',mod,flush=True)
    st=time.monotonic()
    with log.open('wb') as f:
        p=subprocess.Popen(['lean','-t','1','-R',str(src),'-o',str(obj),str(s)],env=env,stdin=subprocess.DEVNULL,stdout=f,stderr=subprocess.STDOUT)
        with lock:processes[p.pid]=p
        try:
            while p.poll() is None:
                limit()
                try:p.wait(timeout=.25)
                except subprocess.TimeoutExpired:pass
            rc=p.returncode
        finally:
            if p.poll() is None:p.kill()
            p.wait()
            with lock:processes.pop(p.pid,None)
    txt=log.read_text()
    if rc or not obj.is_file() or re.search(r'sorryAx|uses .sorry.|^.*: error:',txt,re.M):
        raise ValueError((mod,rc,txt[:1700]))
    for group in re.findall(r'depends on axioms: \[([^\]]*)\]',txt):
        if not set(re.split(r',\s*',group))<={'Classical.choice','propext','Quot.sound'}:raise ValueError('axioms '+mod)
    if mod.endswith('.Receipt') and '.receipt' not in txt:raise ValueError('missing receipt print')
    stat.write_text(stamp+' '+sha(obj)+' '+sha(log))
    print(time.strftime('%T'),'BUILT',mod,round(time.monotonic()-st,2),flush=True)
def run(doc,src,lib,logs,jobs=8,env=None,base='local'):
    key=hashlib.sha256((base+json.dumps(doc['src'],sort_keys=True)).encode()).hexdigest()
    lst=doc['modules']
    if not lst or lst[-1]!='Batch9400.'+doc['tag']+'.Receipt' or set(lst)!=set(doc['src']) or len(lst)!=len(set(lst)):raise ValueError('module plan')
    for mod in lst:
        if not re.fullmatch(r'Batch9400[.]'+re.escape(doc['tag'])+r'[.](?:Paper|Receipt|N[0-9]+[.](?:Spec|Core|C[0-9]+|Phase3Base|SincTuring|ClosedWindow))',mod):raise ValueError('module name')
        if sha(src/(mod.replace('.','/')+'.lean'))!=doc['src'][mod]:raise ValueError('source '+mod)
    def job(m):build(m,src,lib,logs,key,env)
    todo=[]
    with cf.ThreadPoolExecutor(jobs) as pool:
        for m in lst:
            if re.fullmatch(r'(C\d+|Core)',m.rsplit('.',1)[1]):
                todo.append(pool.submit(job,m))
            else:
                for t in todo:t.result()
                todo.clear();job(m)
    print('LEAN_PAGE_OK',doc['tag'],len(lst),doc['count'],flush=True)
if __name__=='__main__':
    logs=Path('leantest');logs.mkdir(exist_ok=True)
    for arg in sys.argv[1:]:
        doc=json.loads(Path('samples',arg,'build.json').read_bytes())
        run(doc,Path('testsrc'),Path('toolkit/lib'),logs)
