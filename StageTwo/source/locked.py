"""Source-only release. Select the pinned Lean installation and lock every Lake dependency."""
from pathlib import Path
import json
from catalog import need,digest as hash_bytes,sha as hash_file,wire
HERE=Path(__file__).resolve().parent
def read(p):return json.loads(p.read_bytes())
import os, platform, shutil, subprocess, sys

TOOL_ID = '5045d0056413266e57c625dcd7c365b10e377c52'
TOOLCHAIN = 'leanprover/lean4:v4.34.1'
MATHLIB = 'd13f23b723b8a846827a245b89c10fc7d3f11612'
ORDER = ('Cli','batteries','Qq','aesop','proofwidgets','importGraph','LeanSearchClient','plausible','mathlib')
LOCKFILES = ('lean-toolchain','lake-manifest.json','lakefile.toml')
BUILD_STYLE = 'source-4.34.1-v2-oai-explicit'

def lock(base):
    for name in LOCKFILES:
        need(hash_file(HERE/name) == base['lock'][name], 'Changed lock file '+name)
    need((HERE/'lean-toolchain').read_text().strip()==TOOLCHAIN, 'Unexpected toolchain')
    items=read(HERE/'lake-manifest.json')['packages']
    pins={p['name']:p['rev'] for p in items}
    need(len(items)==len(ORDER) and set(pins)==set(ORDER) and pins['mathlib']==MATHLIB,
         'Unexpected Lake manifest')
    return pins

def identity(base):
    return {'compiler':TOOL_ID,'dependencies':lock(base),'locks':base['lock'],'style':BUILD_STYLE}

def clean_env():
    env=os.environ.copy()
    for key in tuple(env):
        if key.startswith(('LEAN_', 'LAKE_', 'GIT_DIR', 'GIT_WORK_TREE', 'GIT_INDEX_FILE', 'GIT_OBJECT_DIRECTORY')):
            env.pop(key, None)
    env.update(LEAN_NUM_THREADS='1', ELAN_TOOLCHAIN=TOOLCHAIN,
               GLIBC_TUNABLES='glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1',
               GIT_OPTIONAL_LOCKS='0', GIT_NO_REPLACE_OBJECTS='1')
    if not shutil.which('lean',path=env['PATH']):
        env['PATH']=str(Path.home()/'.elan/bin')+os.pathsep+env['PATH']
    return env

def output(args,env,cwd=HERE):
    return subprocess.check_output(args,env=env,cwd=cwd,text=True).strip()

def compiler(env):
    need(platform.system()=='Linux' and platform.machine()=='x86_64',
         'Use Linux x86-64 for this release.')
    c=shutil.which('lean',path=env['PATH'])
    need(c,'Install elan or Lean 4.34.1 with lake on PATH. See README.md.')
    prefix=Path(output([c,'--print-prefix'],env)).resolve()
    tools=prefix/'bin'
    for item in ('lean','lake'):
        need((tools/item).is_file() and os.access(tools/item,os.X_OK),'Missing tool '+item+' in '+str(tools))
    env['PATH']=str(tools)+os.pathsep+env['PATH']
    version=output([tools/'lean','--version'],env)
    need('version 4.34.1,' in version and TOOL_ID in version and
         output([tools/'lean','--githash'],env)==TOOL_ID,'Lean compiler revision mismatch: '+version)
    return tools,version

def depdir(value):
    if value is None:return HERE/'.lake/packages'
    p=Path(value).expanduser().resolve()
    if (p/'.lake/packages').is_dir():p=p/'.lake/packages'
    need(p.is_dir(),'--deps must be a Lake project or its .lake/packages directory')
    return p

def check_repositories(pins,directory,env,allow_missing=False):
    missing=[]
    for name in ORDER:
        p=directory/name
        if not p.exists() and allow_missing:
            missing.append(name)
            continue
        need((p/'.git').exists(),'No Git checkout for '+name+'. Use a clean pinned Lake project.')
        base=['git','-C',str(p)]
        actual=output(base+['rev-parse','HEAD'],env)
        need(actual==pins[name],f'{name} is at {actual}, expected {pins[name]}. Use a separate clean dependency directory.')
        need(not output(base+['status','--porcelain','--untracked-files=no','--ignore-submodules=none'],env),
             'Modified tracked dependency sources: '+name)
    return missing

def roots(directory):
    return [directory/n/'.lake/build/lib/lean' for n in ORDER]

def incomplete(directory,imports):
    paths=roots(directory)
    for mod in imports:
        ns=mod.partition('.')[0]
        if ns in ('Lean','Init','Std','Lake'):continue
        rel=Path(mod.replace('.','/')+'.olean')
        root=next((p for p in reversed(paths) if (p/rel).is_file()),None)
        if root is None:return str(rel)
        f=root/rel
        if Path(str(f)+'.server').exists():
            for g in (Path(str(f)+'.private'),f.with_suffix('.ir'),f.with_suffix('.ir.sig')):
                if not g.is_file():return str(g.name)
    return ''

def resolve_dependencies(base,directory,env,tools,fetch):
    pins=lock(base)
    need(shutil.which('git',path=env['PATH']),'Git is required to verify Mathlib and its dependencies.')
    missing=check_repositories(pins,directory,env,allow_missing=fetch)
    lost=missing[0] if missing else incomplete(directory,base['external'])
    if lost:
        need(fetch,'Missing dependency '+lost+'. Prepare the pinned Mathlib cache first.')
        print('Fetching pinned Lake dependencies and Mathlib cache. No lake update.',flush=True)
        subprocess.run([tools/'lake','exe','cache','get'],cwd=HERE,env=env,check=True)
        pins=lock(base)
        check_repositories(pins,directory,env)
        lost=incomplete(directory,base['external'])
        need(not lost,'Incomplete Mathlib cache: '+lost+'. Retry lake exe cache get in psi094.')
    paths=[str(p.resolve()) for p in roots(directory) if p.is_dir()]
    for p in paths:
        need(os.pathsep not in p and not (Path(p)/'Psi094').exists() and not (Path(p)/'Opt').exists(),
             'Unexpected import path '+p)
    print('LOCK_OK Lean 4.34.1',TOOL_ID,'Mathlib',pins['mathlib'],'Git pins',len(pins),flush=True)
    return paths
