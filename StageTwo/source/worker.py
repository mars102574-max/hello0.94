"""Direct300 v1. Never treat numerical data, a page or a partial run as a complete slice."""
import sys,os,fcntl,shutil,time,json,hashlib,re,subprocess
from pathlib import Path
from catalog import wire,need,sha,index,digest
from scan import Scan,validate
from hp import atomic
from prove import run,build
from combine import seal,tree
from paper import place
from emit import emit
import locked
ROOT=Path.cwd()
SHARED=Path(__file__).resolve().parent
def link(p,q):
    if q.is_symlink() and q.resolve()==p.resolve():return
    need(not q.is_symlink() and not q.exists(),'object collision '+str(q))
    q.parent.mkdir(parents=True,exist_ok=True)
    q.symlink_to(os.path.relpath(p,q.parent))
def environment(a,lib):
    if a['mode'] in ('coordinates','emit'):
        need(subprocess.check_output(['lean','--githash'],text=True).strip()==locked.TOOL_ID,'expected Lean 4.34.1')
        return None
    base=json.loads((SHARED/'lock.json').read_bytes())
    env=locked.clean_env()
    tools,version=locked.compiler(env)
    paths=locked.resolve_dependencies(base,locked.depdir(Path(a['deps']) if a['deps'] else None),env,tools,not a['offline'])
    link(SHARED/'lib/Batch9400/Bridge.olean',lib/'Batch9400/Bridge.olean')
    env['LEAN_PATH']=os.pathsep.join([str(lib),str(SHARED/'lib'),*paths])
    return env
def manifest(dest,key):
    filename=dest/(key+'.sha256')
    tmp=filename.with_suffix('.tmp')
    with tmp.open('w') as f:
        for part in ['src','objects','logs','pages']:
            for parent,dirs,files in os.walk(dest/part):
                dirs.sort()
                for fn in sorted(files):
                    p=Path(parent)/fn
                    if p.is_symlink() or fn.endswith('.part'):continue
                    f.write(sha(p)+'  '+str(p.relative_to(dest))+'\n')
    tmp.replace(filename)
    return sha(filename)
def assemble(plan,a,env,lib,src,logs):
    nodes=[]
    for key,t in plan.items():
        folder=ROOT/'results'/key
        fp=folder/'success.json'
        need(fp.is_file(),'Missing result '+key)
        rec=json.loads(fp.read_text())
        need(rec['release']==a['release'] and rec['status']=='SLICE_OK' and rec['slice']==t,'wrong result '+key)
        s=rec['root'];need((s['lo'],s['hi'],s['count'],s['tag'],s['sealed'])==(t['lo'],t['hi'],t['count'],key,True),'assignment '+key)
        sums=folder/(key+'.sha256')
        need(sha(sums)==rec['manifest'],'changed manifest')
        found=False
        with sums.open() as f:
            for line in f:
                code,name=line.rstrip('\n').split('  ',1)
                p=folder/name
                need(not Path(name).is_absolute() and '..' not in Path(name).parts and not p.is_symlink() and p.resolve().is_relative_to(folder.resolve()) and sha(p)==code,'invalid return '+name)
                if name.startswith('objects/') and name.endswith('.olean'):
                    sub=name[len('objects/'):]
                    need(sub==key+'Proof.olean' or sub.startswith('Batch9400/'+key),'foreign module '+name)
                    if sub==key+'Proof.olean':found=True
                    link(p,lib/sub)
        need(found,'no proof module '+key)
        nodes.append(s)
    last=tree(nodes,'AllSlices',src,lib,logs,env,a['release'],True)
    print('ASSEMBLY_OK',last,flush=True)

def main(a):
    key=a['key'];base=a['release'];mode=a['mode']
    plan=index((SHARED/'index.csv').read_bytes())
    dest=ROOT/'results'/(key or 'Collector')
    src,lib,logs=(dest/k for k in ('src','objects','logs'))
    for p in (src,lib,logs):p.mkdir(parents=True,exist_ok=True)
    env=environment(a,lib)
    if mode=='assemble':return assemble(plan,a,env,lib,src,logs)
    if mode=='doctor':
        import flint
        print('DOCTOR_OK',flint.__version__,base,flush=True);return
    d=plan[key]
    program=ROOT/'inputs'/key/(key+'.lean')
    start=a['start_page'];end=min(d['pages'],start+a['pages']) if a['pages'] else d['pages']
    need(start<end,'start-page outside task')
    whole=start==0 and end==d['pages']
    close=(whole or a['close_range']) and mode!='coordinates'
    tag=key if whole else key+f'Range{start}To{end}'
    status=dest/'progress.json'
    print('START',key,start,end,'of',d['pages'],'mode',mode,flush=True)
    print('WORKSPACE',dest,flush=True)
    nodes=[];count=0
    def step(q,label,query,j=None):
        need(shutil.disk_usage(ROOT).free>((1 if mode=='coordinates' else 3)<<30),'disk space low; move the entire Direct300 directory to a larger volume and resume')
        folder=dest/'pages'/(f'{j//1000:04}' if j is not None else 'guards')/label
        info,ms=q.obtain(folder,query)
        if j is not None:validate(d,j,info)
        else:need(query==f"W {info['lo']} {info['hi']}",'wrong guard')
        with (folder/'page.json').open() as f:need(json.load(f)==info,'metadata changed')
        if mode=='coordinates':
            place(src,label,info,ms)
            return info,None
        f=folder/'build.json'
        if f.is_file():
            doc=json.loads(f.read_bytes())
            need((doc['tag'],doc['lo'],doc['hi'],doc['count'],doc['sha256'])==(label,info['lo'],info['hi'],len(ms),info['sha256']),'wrong source checkpoint')
        else:doc=emit(folder,label,src)
        if env is not None:
            run(doc,src,lib,logs,a['jobs'],env,base)
        else:
            for m in doc['modules']:
                need(sha(src/(m.replace('.','/')+'.lean'))==doc['src'][m],'changed source')
        return info,doc
    initial=previous=None
    with Scan(program,a['jobs'],dest) as q:
        for j in range(start,end):
            label=key+f'P{j:07}'
            info,doc=step(q,label,f'P {j}',j)
            if previous:
                need(previous['hi']==info['lo'] and previous['prefix_hi']==info['prefix_lo'],'height/rank discontinuity')
            else:initial=info
            previous=info
            count+=info['count']
            if doc:nodes.append(dict(tag=label,lo=info['lo'],hi=info['hi'],count=doc['count'],width=doc['width'],commit=digest(wire(doc))))
            atomic(status,wire(dict(slice=key,start=start,stop=j+1,pages=d['pages'],mode=mode,count=count,hi=info['hi'])))
            print('PAGE_OK',key,j,'of',d['pages'],info['lo'],info['hi'],info['count'],'rate',info['rate'],flush=True)
        lo,hi,l,r=initial['lo'],previous['hi'],initial['prefix_lo'],previous['prefix_hi']
        need(count==r-l,'wrong range count')
        if whole:need((lo,hi,l,r,count)==(d['lo'],d['hi'],d['nl'],d['nh'],d['count']),'wrong full coverage')
        if not close:
            print('COORDINATES_OK' if whole else 'PARTIAL_OK',key,mode,count,'no complete receipt');return
        # Two extra intervals are evidence for Turing's bounds only.
        il,left=step(q,tag+'Left',f'W {lo-20} {lo}')
        ir,right=step(q,tag+'Right',f'W {hi} {hi+20}')
        need(il['prefix_hi']==l and ir['prefix_lo']==r,'guard rank')
    expected=(ROOT/'inputs'/key/(key+'Proof.lean')).read_bytes() if whole else None
    final=seal(nodes,tag,left,right,l,r,src,lib,logs,env,base,expected)
    if not whole:
        print('RANGE_PROOF_OK' if env is not None else 'RANGE_SOURCE_OK',tag,lo,hi,count,'partial only',flush=True);return
    if mode=='emit':
        print('SOURCE_OK',key,count,flush=True);return
    result=dict(release=base,status='SLICE_OK',slice=d,root=final,manifest=manifest(dest,key))
    atomic(dest/'success.json',wire(result))
    print('SLICE_OK',key,count,result['manifest'],flush=True)
if __name__=='__main__':
    with open('.run.lock','a') as guard:
        try:
            need(sys.version_info>=(3,10) and __debug__,'normal Python >=3.10 required')
            fcntl.flock(guard,fcntl.LOCK_EX|fcntl.LOCK_NB)
            main(json.loads(sys.argv[1]))
        except BlockingIOError:sys.exit('Workspace already active')
        except KeyboardInterrupt:sys.exit('Interrupted. Resume using the same command.')
        except Exception as exc:sys.exit('FAILED '+str(exc))
