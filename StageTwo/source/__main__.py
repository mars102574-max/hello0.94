"""Execute the Direct300 release with Python 3.10+. No zero locations are loaded."""
import sys,os,argparse,hashlib,json,shutil,zipfile,fcntl,tempfile
from pathlib import Path
from catalog import index,digest,sha,need
from packages import check
def main():
    need(sys.version_info>=(3,10) and __debug__,'use Python 3.10+ without -O')
    parser=argparse.ArgumentParser(prog='python3 00-Direct300.zip')
    parser.add_argument('key',nargs='?',help='S0001 to S9400, default mode searches and proves')
    group=parser.add_mutually_exclusive_group()
    for key in ('inspect','inspect-all','doctor','coordinates','emit','assemble'):
        group.add_argument('--'+key,action='store_true')
    parser.add_argument('--jobs',default=8,type=int,choices=range(1,9))
    parser.add_argument('--pages',type=int,help='limit the number of internal pages')
    parser.add_argument('--start-page',type=int,default=0)
    parser.add_argument('--close-range',action='store_true',help='also prove the bounds for a proper subrange')
    parser.add_argument('--deps',type=Path,help='existing pinned Lake project or its package folder')
    parser.add_argument('--offline',action='store_true',help='use only locally prepared dependencies')
    parser.add_argument('--trust-workers',action='store_true')
    a=parser.parse_args()
    need(a.start_page>=0 and (a.pages is None or a.pages>0),'bad page range')
    if a.inspect_all or a.doctor or a.assemble:
        need(not a.key and a.pages is None and a.start_page==0 and not a.close_range,'unexpected arguments')
    else:need(bool(a.key),'select one key, for example S0001')
    if a.assemble:need(a.trust_workers,'Use --trust-workers only with controlled workspaces.')
    if a.close_range:need(not a.coordinates and not a.inspect,'--close-range requires proof generation')
    archive=Path(sys.argv[0]).resolve()
    home=archive.parent
    with zipfile.ZipFile(archive) as z:
        raw=z.read('registry.json');version=digest(raw)
        need(version=='b483df6f111e07a94167844bb00bea87cf63bf0ee0ea1fdfd26093fd7035793c','release mismatch')
        reg=json.loads(raw)
        def member(k):
            b=z.read(k)
            need([len(b),digest(b)]==reg[k],k+' mismatch')
            return b
        plan=index(member('index.csv'))
        template=member('Search.lean.in').decode()
        hashes={s.split()[1]:s.split()[0] for s in member('SLICES.sha256').decode().splitlines()}
        def loadkey(key):
            need(key in plan,'Unknown slice')
            name=key+'.zip'
            choices=[p for p in (home/name,home/'slices'/name) if p.is_file()]
            need(choices,'missing '+name+' next to common ZIP or inside slices/')
            for p in choices:
                contents=check(p,plan[key],template,hashes['slices/'+name])
            return contents
        if a.inspect_all:
            for key in plan:loadkey(key)
            print('ALL_INPUTS_OK',len(plan),'slices',sum(d['count'] for d in plan.values()),'ordinates');return
        if a.key:
            job=loadkey(a.key)
            print('INPUT_OK',plan[a.key],flush=True)
        if a.inspect:return
        mode=next((v for v in ['coordinates','emit','assemble','doctor'] if getattr(a,v)),'run')
        root=home/'Direct300'/version[:16]
        root.mkdir(parents=True,exist_ok=True)
        group=root/'shared'
        with (root/'.install.lock').open('a') as lock:
            fcntl.flock(lock,fcntl.LOCK_EX)
            if not group.exists():
                need(shutil.disk_usage(root).free>3*2**30,'not enough space to install library')
                print('INSTALL',group,flush=True)
                with tempfile.TemporaryDirectory(dir=root) as tmp:
                    st=Path(tmp)/'new'
                    for item in z.infolist():
                        k=item.filename
                        if k not in reg:continue
                        need(not k.startswith('/') and '..' not in k and '\\' not in k and not item.is_dir(),'archive path')
                        z.extract(item,st)
                    st.rename(group)
            stamp=root/'checked.json'
            last=json.loads(stamp.read_bytes()) if stamp.exists() else {}
            tokens={}
            for k,(size,code) in reg.items():
                f=group/k
                need(f.is_file() and not f.is_symlink(),'invalid shared file '+k)
                x=f.stat()
                tok=[x.st_dev,x.st_ino,x.st_ctime_ns,x.st_size]
                need(x.st_size==size,'bad size '+k)
                if last.get(k)!=tok:need(sha(f)==code,'bad hash '+k)
                tokens[k]=tok
            if last!=tokens:
                tmp=stamp.with_suffix('.tmp');tmp.write_text(json.dumps(tokens));tmp.replace(stamp)
            if a.key:
                fld=root/'inputs'/a.key;fld.mkdir(parents=True,exist_ok=True)
                for k,v in job.items():
                    f=fld/k
                    if not f.exists():
                        t=f.with_suffix('.temp');t.write_bytes(v);t.replace(f)
                    need(not f.is_symlink() and f.read_bytes()==v,'input in workspace changed '+k)
        print('SHARED_OK',len(reg),'release',version,flush=True)
        if a.deps:a.deps=str(a.deps.expanduser().resolve())
        flags=dict(vars(a),mode=mode,release=version)
    os.chdir(root)
    os.execv(sys.executable,[sys.executable,'-B',str(group/'worker.py'),json.dumps(flags)])
if __name__=='__main__':
    try:main()
    except KeyboardInterrupt:sys.exit('Interrupted. Preserve Direct300 and resume.')
    except Exception as e:sys.exit('FAILED '+repr(e))
