"""Generate Lean proof modules from independent 102-bit isolations.
The verified coarser sign intervals and the fine arithmetic are separate.
Form the union of endpoint signs even if the RS index changes inside a page.
"""
import os,sys,math,shutil,contextlib,io,json
from decimal import Decimal,localcontext
from pathlib import Path
from types import SimpleNamespace
from hp import Q, D, need, digest, atomic, decode
from paper import place
import fast_math as fm
import batch_gen_stage2 as bg
U=1<<20
S=Q//U
def floor_nu(v):return int((Decimal(v)/U/fm.TWO_PI).sqrt())
def line(v):return 'true' if v else 'false'
def datafile(d,tag,nu,a,wa,records,sharp):
    la,lb,neg,num,den=bg.find_smooth_log_rep(nu)
    step=next(k for k in [32,16,8,4,2] if k*num<den)
    n={32:48,16:48,8:52,4:80,2:160}[step]
    text=f"""import Batch9400.Bridge
import Psi094.Interp.Cache
import {tag}.Phase3Base
namespace Generated.{tag}.SincTuring
open Buthe.StageTwo.Opt Buthe.StageTwo.FastStage2
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.OSFFTSincNarrow Buthe.Opt.OneShotZeroBracket
open Buthe.Opt.Stage2ClosedWindowDemo Buthe.Opt.Stage2TopWindowGlue
open _root_.Psi094.Direct
open Generated.{tag} Generated.{tag}.Core Generated.{tag}.Phase3
set_option maxRecDepth 262144
set_option maxHeartbeats 0
def anchorU0 : Nat := {a['u0']}
def anchor128 : ThetaAnchor :=
  {{ u0 := F128.ofInt anchorU0, invU0 := F128.ofRat false 1 anchorU0,
     logU0 := (log2F.smul {a['a2']}).add (log3F.smul {a['a3']}) }}
def logNuDelta : F128 := (log1p128 {step} {n} (F128.ofRat {line(neg)} {num} {den})).getD F128.zero
def logNu128 : F128 := ((log2F.smul {la}).add (log3F.smul {lb})).add logNuDelta
theorem logNuDelta_ok : log1p128 {step} {n} (F128.ofRat {line(neg)} {num} {den}) = some logNuDelta := by decide +kernel
def epsGrid48 : Nat := {wa['epsGrid48']}
def winAnchor : SincWindowAnchor where
"""
    text+=''.join(f'  {k} := {v}\n' for k,v in wa.items() if k not in ('p0_96','p1_96','p2_128'))
    points=',\n  '.join('⟨'+str(x)+', '+line(neg)+', '+str(st)+', ['+
          ','.join(f'⟨{r},{s}⟩' for r,s in sl)+']⟩' for x,neg,st,sl in records)
    text+=f"""
def samples : List _root_.Batch9400.Sample := [
  {points}]
def stencils := _root_.Batch9400.scans samples
theorem winAnchor_ok : checkSincWindowAnchor anchor128 logNu128 winAnchor = true := by decide +kernel
theorem values_ok : samples.all (_root_.Batch9400.test {line(sharp)} winAnchor) = true := by decide +kernel
theorem stencils_ok : _root_.Psi094.Q40.checkGridStencilsOSFFT cert core fullPb logNu128 epsGrid48 stencils = true := by decide +kernel
end Generated.{tag}.SincTuring
"""
    # A shared 16-point stencil can be consumed by many neighboring signs.
    # Split every new run at 128 points to bound kernel reductions.
    from group import group
    bins,idx=group([(r[2],r[3]) for r in records],128)
    gridflag=next(l for l in text.splitlines() if l.startswith('theorem stencils_ok :'))
    extra=[]
    for i,block in enumerate(bins):
        runs=', '.join('('+str(j)+', ['+', '.join(f'⟨{x},{y}⟩' for x,y in vs)+'])' for j,vs in block)
        extra.append(f'def cache{i} : List (Nat × List CN48) := [{runs}]\n')
        extra.append(gridflag.replace('stencils',f'cache{i}')+'\n')
    runs=' ++ '.join('cache'+str(i) for i in range(len(bins)))
    extra.append(f'def cached := {runs}\ndef offsets : List Nat := {idx}\n')
    extra.append('theorem sharing : _root_.Psi094.Interp.Cache.covers cached offsets stencils = true := by decide +kernel\n')
    text=text.replace(gridflag,''.join(extra))
    (d/'SincTuring.lean').write_text(text)
    p=d/'ClosedWindow.lean'
    t=p.read_text().split('private theorem hAllEvenGains')[0]
    step=next(l for l in t.splitlines() if 'checkGridStencilsOSFFT_sound hLogNu' in l)
    pred='(_root_.Psi094.Interp.Cache.sampleOK cert epsGrid48)'
    proof='('+step.strip().replace('stencils_ok','cache0_ok')+')'
    for i in range(1,len(bins)):
        pref=' ++ '.join('cache'+str(j) for j in range(i))
        proof='(_root_.Psi094.Interp.Cache.append (P:='+pred+') (rs:='+pref+') (ss:=cache'+str(i)+') '+proof+' ('+step.strip().replace('stencils_ok',f'cache{i}_ok')+'))'
    t=t.replace(step,'  _root_.Psi094.Interp.Cache.covers_sound (P:='+pred+') sharing\n    '+proof)
    t=t.replace('set_option maxRecDepth 262144','set_option maxRecDepth 262144\nset_option maxHeartbeats 4500000')
    t+=f"""
def positions := _root_.Batch9400.marks samples
theorem confirmed : ∀ p ∈ positions, _root_.Batch9400.signed p :=
  _root_.Batch9400.signs (xs:=samples) (sharp:={line(sharp)})
    (_root_.Psi094.Direct.checkSincWindowAnchor_sound hAnchor128Valid hLogNu winAnchor_ok)
    (by decide +kernel) values_ok hGridStencils
#print axioms confirmed
end Generated.{tag}.ClosedWindow
"""
    p.write_text(t)
def grid(src,tag,lo,hi,nu):
    mod=f'Batch9400.{tag}.N{nu}'
    d=src/mod.replace('.','/')
    # Compute the finite polynomial for each RS index separately. A change
    # in index between the endpoints therefore cannot invalidate an anchor.
    buf=max(16,(48-(hi-lo)+1)//2)
    k=max(4,4*math.ceil(nu/4096))
    arg=SimpleNamespace(t_lo=lo,t_hi=hi,buffer_width=buf,window_width=hi-lo,q40=True,direct=True,
                        poly16=True,max_width=1,sieve_chunks=k,out_dir=d,module_prefix=mod,max_windows=1)
    paths,a,g,t0,h=bg.run_top_osfft_pipeline(arg,head_terms=nu)
    assert h==49152
    l=max(lo*U+1,math.floor(fm.TWO_PI*nu**2*U)+1)
    r=min(hi*U,math.floor(fm.TWO_PI*(nu+1)**2*U))
    wa=fm.build_window_anchor(nu,t0,h,20,U,g['eps_grid48'],l,r)
    sharp=nu>=100
    def probe(x):
        j=(x-t0)//h-7
        sl=g['s_grid'][j:j+16]
        e,z=fm.eval_poly16(wa,x,j,sl,first_order=True,sharp=sharp)
        if abs(z)*fm.Q48>e*Decimal('1.05'):return (x,z<0,j,sl)
    return mod,d,paths,a,wa,sharp,probe,[]
def receipt(src,tag,lo,hi,ps,grids):
    p=src/'Batch9400'/tag/'Receipt.lean'
    ns=f'Batch9400.{tag}'
    cs=[v[0]+'.ClosedWindow' for v in grids.values() if v[-1]]
    imports=''.join(f'import {m}\n' for m in [ns+'.Paper','Batch9400.Bridge',*cs])
    raw=','.join(f'({a},{b})' for a,b in ps)
    total=sum(b-a for a,b in ps)
    if cs:
        terms=' ++ '.join('Generated.'+k+'.positions' for k in cs)
        proofs=['Generated.'+k+'.confirmed' for k in cs]
        proof=proofs[0]
        for q in proofs[1:]:proof=f'(_root_.Batch9400.append {proof} {q})'
        gain=f'(_root_.Batch9400.roots (rs:=rows) {proof} (by decide +kernel))'
    else:
        gain='(by simp [rows])'
    t=imports+f"""
namespace {ns}
open Psi094.Shard
set_option maxRecDepth 262144
set_option maxHeartbeats 8000000
def rows : Data := [{raw}]
theorem aligned : contained narrow rows = true := by decide +kernel
theorem receipt : Sheet {lo} {hi} {len(ps)} {total} rows :=
  ⟨by decide, by decide +kernel, {gain}, by decide +kernel, by decide +kernel⟩
#print axioms receipt
#print axioms aligned
end {ns}
"""
    p.write_text(t)
    return total
def generate(folder,tag,src,xs,info):
    lo=info['lo'];hi=info['hi']
    paper=place(src,tag,info,xs)
    grids={};ps=[]
    for j,m in enumerate(xs):
        # Find two certified signs surrounding the *entire* fine interval.
        lower=max(lo*U+1,(xs[j-1]+m)//(2*S)+1 if j else 0)
        upper=min(hi*U,(m+xs[j+1])//(2*S)-1 if j+1<len(xs) else hi*U)
        sides=[]
        for left in (True,False):
            x0=(2*m-1)//(2*S) if left else (2*m+1+2*S-1)//(2*S)
            slack=x0-lower if left else upper-x0
            need(slack>=0,('Q20 resolution exhausted',tag,j,m))
            best=None
            # Sign margins are checked by the Lean kernel again.
            for s in sorted(set([0,1,2,3]+[2**e for e in range(2,22)]+[slack])):
                if s>slack:break
                x=x0-s if left else x0+s
                nu=floor_nu(x)
                if nu not in grids:grids[nu]=grid(src,tag,lo,hi,nu)
                z=grids[nu][-2](x)
                if z and z[1]==((info['first_sign']<0) ^ (j%2!=0) ^ (not left)):
                    best=(nu,z);break
            need(best is not None,('sign unresolved',tag,j,m,left,slack))
            sides.append(best)
        for u,v in sides:grids[u][-1].append(v)
        a,b=(z[0] for _,z in sides)
        need(a<b and (not ps or ps[-1][1]<a) and a*(2*S)<=2*m-1 and 2*m+1<=b*(2*S),'alignment')
        ps.append((a,b))
    modules=[paper]
    for nu,(mod,d,files,a,wa,sharp,_,entries) in grids.items():
        if not entries:
            shutil.rmtree(d);continue
        datafile(d,mod,nu,a,wa,entries,sharp)
        modules.extend(mod+'.'+f.stem for f in files if f.stem!='ClosedWindow')
        modules.extend([mod+'.SincTuring',mod+'.ClosedWindow'])
    width=receipt(src,tag,lo,hi,ps,grids)
    modules.append('Batch9400.'+tag+'.Receipt')
    return dict(tag=tag,lo=lo,hi=hi,count=len(xs),width=width,modules=modules,pairs=ps)
def emit(folder,tag,src):
    r=json.loads((folder/'page.json').read_text())
    x=(folder/'centers.d13').read_bytes()
    need(digest(x)==r['sha256'],'bad centers')
    xs=decode(r['lo'],x);need(len(xs)==r['count'],'bad count')
    with localcontext() as c:
        c.prec=100
        with (folder/'generator.log').open('w') as log,contextlib.redirect_stdout(log):
            doc=generate(folder,tag,src,xs,r)
    doc['sha256']=r['sha256']
    doc['src']={m:digest((src/(m.replace('.','/')+'.lean')).read_bytes()) for m in doc['modules']}
    atomic(folder/'build.json',json.dumps(doc,sort_keys=True).encode())
    print('EMITTED',tag,len(xs),doc['width'],len(doc['modules']),flush=True)
    return doc
