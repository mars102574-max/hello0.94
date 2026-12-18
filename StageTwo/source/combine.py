"""Pure Lean stitching and two independent Turing bounds. The emitter only proposes data."""
from pathlib import Path
from decimal import Decimal
from catalog import need,wire,digest
from prove import build
from hp import atomic
import batch_gen_stage2 as bg
D=1<<20
def certificate_source(key,lo,hi,l,r):
    # All counts in the conclusion are checked from the bound proofs and root existence.
    return f"""import DirectCertificate.Guard
import Batch9400.{key}Body.Receipt
import Batch9400.{key}Limits

namespace DirectCertificate.{key}
open Psi094.Shard Buthe.StageTwo
set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 5000000
def rows : Data := Batch9400.{key}Body.rows
def width : Nat := Batch9400.{key}Body.totalWidth
theorem receipt : Sheet {lo} {hi} {r-l} width rows :=
  Batch9400.{key}Body.receipt
theorem lower_count : {l} ≤ ZetaWindow.count 0 ({lo} : ℝ) :=
  Batch9400.{key}Limits.lower_bound
theorem upper_count : ZetaWindow.count 0 ({hi} : ℝ) ≤ {r} :=
  Batch9400.{key}Limits.upper_bound
theorem complete : Sealed {lo} {hi} {r-l} rows :=
  receipt.seal (by simpa using lower_count) (by simpa using upper_count)
    (l:={l}) (h:={r}) (by decide)
theorem exact_count : ZetaWindow.count ({lo} : ℝ) ({hi} : ℝ) = {r-l} := by
  simpa only [Nat.cast_ofNat] using complete.2
#print axioms complete
#print axioms exact_count
end DirectCertificate.{key}
"""
def steps(x,y,pairs):
    st=[];h=D//32
    for a,b in pairs:
        need(x<=a<b<=y,'guard order')
        while x<a:
            x=min(x+h,a);st.append((x,[]))
        st.append((b,[(a,b)]));x=b
    while x<y:
        x=min(x+h,y);st.append((x,[]))
    return bg._fmt_turing_steps(st)
def limits(key,left,right,l,r):
    lo=left['hi'];hi=right['lo'];x=left['lo'];y=right['hi']
    t=bg.find_smooth_anchor(Decimal(x+lo)/2)
    u=bg.find_smooth_anchor(Decimal(hi+y)/2)
    lt=steps(x*D,lo*D,left['pairs'])
    rt=steps(hi*D+1,y*D,right['pairs'])
    return f"""import Batch9400.{left['tag']}.Receipt
import Batch9400.{right['tag']}.Receipt
import DirectCertificate.Guard

namespace Batch9400.{key}Limits
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt
open Buthe.Opt.Stage2TopWindowGlue
set_option maxRecDepth 262144
set_option maxHeartbeats 0
set_option autoImplicit false
set_option Elab.async false

def before : List TuringStep := {lt}
def after : List TuringStep := {rt}
theorem lower_bound : {l} ≤ ZetaWindow.count 0 ({lo}:ℝ) := by
  have h := DirectCertificate.lower (i:={t['a2']}) (j:={t['a3']}) (n:={l}) (ts:=before)
    Batch9400.{left['tag']}.receipt (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using h
theorem upper_bound : ZetaWindow.count 0 ({hi}:ℝ) ≤ {r} := by
  have h := DirectCertificate.upper (i:={u['a2']}) (j:={u['a3']}) (n:={r}) (ts:=after)
    Batch9400.{right['tag']}.receipt (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using h
#print axioms lower_bound
#print axioms upper_bound
end Batch9400.{key}Limits
"""
def join_text(parts,tag,final=False):
    def term(lst):
        if len(lst)==1:
            p=lst[0]
            n=('DirectCertificate.' if p.get('sealed') else 'Batch9400.')+p['tag']
            return n+'.rows',n+'.receipt'
        i=len(lst)//2
        a,b=term(lst[:i]);c,d=term(lst[i:])
        return f'({a} ++ {c})',f'(Sheet.append {b} {d})'
    need(parts and all(x['hi']==y['lo'] for x,y in zip(parts,parts[1:])),'join gap')
    a=parts[0]['lo'];b=parts[-1]['hi']
    n=sum(q['count'] for q in parts);w=sum(q['width'] for q in parts)
    rows,proof=term(parts)
    text=''.join('import '+(p['tag']+'Proof' if p.get('sealed') else 'Batch9400.'+p['tag']+'.Receipt')+'\n' for p in parts)
    if final:text+='import S0001Proof\nimport S9400Proof\n'
    text+=f"""
namespace Batch9400.{tag}
open Psi094.Shard
set_option maxRecDepth 262144
set_option maxHeartbeats 5000000
def rows : Data := {rows}
def totalWidth : Nat := {w}
theorem receipt : Sheet {a} {b} {n} totalWidth rows := {proof}
#print axioms receipt
"""
    if final:
        need((a,b,n)==(16384,32200000000,109451924791),'wrong global shape')
        text+="""
theorem complete : Sealed 16384 32200000000 109451924791 rows :=
  receipt.seal (l:=17905) (h:=109451942696)
    (by simpa using DirectCertificate.S0001.lower_count)
    (by simpa using DirectCertificate.S9400.upper_count) (by decide)
#print axioms complete
"""
    text+='end Batch9400.'+tag+'\n'
    return dict(lo=a,hi=b,count=n,width=w,tag=tag),text
def compile_text(mod,text,key,src,lib,logs,env):
    atomic(src/(mod.replace('.','/')+'.lean'),text.encode())
    if env is not None:
        build(mod,src,lib,logs,digest((key+text).encode()),env)
        if mod.endswith('Proof') or mod=='Batch9400.AllSlices.Receipt':
            log=(logs/(mod+'.log')).read_text()
            need('.complete' in log and 'sorry' not in log,'final theorem audit')
def tree(nodes,tag,src,lib,logs,env,base,global_proof=False):
    depth=0
    while True:
        out=[]
        for i in range(0,len(nodes),8):
            part=nodes[i:i+8];t=tag if len(nodes)<=8 else f'{tag}L{depth}I{i//8}'
            d,text=join_text(part,t,global_proof and len(nodes)<=8)
            d['commit']=digest(wire(part)+text.encode())
            compile_text('Batch9400.'+t+'.Receipt',text,base+d['commit'],src,lib,logs,env)
            out.append(d)
        if len(out)==1:return out[0]
        nodes=out
        depth+=1
def seal(nodes,key,left,right,l,r,src,lib,logs,env,base,proof_source=None):
    data=tree(nodes,key+'Body',src,lib,logs,env,base)
    a,b=data['lo'],data['hi']
    need((left['hi'],right['lo'],r-l)==(a,b,data['count']),'guard linkage failed')
    cmd=limits(key,left,right,l,r)
    link=digest(wire([data,left,right])+cmd.encode())
    compile_text('Batch9400.'+key+'Limits',cmd,base+link,src,lib,logs,env)
    text=certificate_source(key,a,b,l,r)
    if proof_source is not None:need(proof_source==text.encode(),'different final theorem')
    compile_text(key+'Proof',text,base+link,src,lib,logs,env)
    return dict(data,tag=key,commit=digest((base+link+text).encode()),sealed=True)
