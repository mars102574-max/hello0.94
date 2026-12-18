"""Serialization of locations chosen in Lean. No locator or table interface."""
import hashlib,json,os,sys
from pathlib import Path
from catalog import need,digest,wire
Q=1<<101
D=1<<102
def atomic(p,b):
    p=Path(p)
    p.parent.mkdir(parents=True,exist_ok=True)
    tmp=p.with_suffix(p.suffix+'.part')
    tmp.write_bytes(b);tmp.replace(p)
def encode(lo,centers):
    out=bytearray()
    base=lo*Q
    for m in centers:
        delta=m-base
        need(delta>0,'centers not ordered')
        out+=delta.to_bytes(13,'little') if delta<1<<104 else bytes(13)+m.to_bytes(20,'little')
        base=m
    return bytes(out)
def decode(lo,raw):
    base=lo*Q;i=0;out=[]
    while i<len(raw):
        need(i+13<=len(raw),'truncated d13')
        v=int.from_bytes(raw[i:i+13],'little');i+=13
        if v:base+=v
        else:
            need(i+20<=len(raw),'truncated absolute center')
            v=int.from_bytes(raw[i:i+20],'little');i+=20
            need(v-base>=1<<104,'noncanonical escape');base=v
        out.append(base)
    return out
def verify(lo,hi,l,r,rows):
    need(0<lo<hi<=40000000000 and hi-lo<=32 and 0<=l<=r and r-l==len(rows)<=1024,'inconsistent counts')
    prev=lo*D
    for j,(m,b) in enumerate(rows):
        need(prev<2*m-1 and 2*m+1<=hi*D and b in (0,1),'nonseparation or bounds')
        if j:need(b!=rows[j-1][1],'order of signs')
        prev=2*m+1
def store(folder,request,line,source):
    fields=line.split()
    need(len(fields)>=6 and fields[0]=='OK','missing numerical result')
    a,b,l,r,rate=map(int,fields[1:6])
    need(rate in [64,128,256,512,1024,2048,4096,8192],'bad scan rate')
    pairs=[tuple(map(int,s.split(','))) for s in fields[6:]]
    verify(a,b,l,r,pairs)
    centers=[m for m,_ in pairs]
    raw=encode(a,centers)
    need(decode(a,raw)==centers,'bad delta coding')
    d=dict(query=request,program=source,lo=a,hi=b,prefix_lo=l,prefix_hi=r,count=r-l,
           rate=rate,first_sign=(1-2*pairs[0][1] if pairs else 0),sha256=digest(raw),
           center_bits=101,radius_bits=102,work_bits=300)
    d['record']=digest(wire(d))
    atomic(folder/'centers.d13',raw)
    atomic(folder/'page.json',wire(d))
    return d,centers
def restore(folder,request,source):
    d=json.loads((folder/'page.json').read_bytes())
    sig=d.pop('record')
    need(sig==digest(wire(d)) and d['query']==request and d['program']==source and d['work_bits']==300,'wrong checkpoint')
    d['record']=sig
    raw=(folder/'centers.d13').read_bytes()
    need(digest(raw)==d['sha256'],'corrupt coordinates')
    ms=decode(d['lo'],raw)
    need(d['count']==len(ms) and (d['first_sign'] in (1,-1) if ms else d['first_sign']==0),'bad stored header')
    verify(d['lo'],d['hi'],d['prefix_lo'],d['prefix_hi'],[(m,int(d['first_sign']<0)^(j%2)) for j,m in enumerate(ms)])
    return d,ms
