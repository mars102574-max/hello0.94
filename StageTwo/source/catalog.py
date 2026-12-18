"""Create only interval specifications. No zero positions or seeds."""
import csv,hashlib,re,sys,os,io,zipfile,json
from pathlib import Path as P
END=32200000000
TOTAL=109451924791
def need(x,msg):
    if not x:raise ValueError(str(msg))
def digest(data):return hashlib.sha256(data).hexdigest()
def wire(d):return (json.dumps(d,sort_keys=True,separators=(',',':'))+'\n').encode()
def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(2**20),b''):h.update(b)
    return h.hexdigest()
def index(p):
    tab={};a,r=16384,17905
    for i,t in enumerate(csv.DictReader(io.StringIO(p.decode('utf8'))),1):
        k=f'S{i:04}'
        lo,hi,n,m,c=(int(t[x]) for x in ('lo_exclusive','hi_inclusive','prefix_lo','prefix_hi','target_count'))
        need(t['slice']==k and (lo,n)==(a,r) and lo<hi<=END and m-n==c>0,'invalid boundaries '+k)
        tab[k]=dict(label=k,lo=lo,hi=hi,nl=n,nh=m,count=c,pages=(hi-lo+15)//16)
        a,r=hi,m
    need(len(tab)==9400 and (a,r)==(END,109451942696) and sum(d['count'] for d in tab.values())==TOTAL,'incomplete plan')
    return tab
def render(temp,d):
    for k,v in d.items():
        sub='@'+k.upper()+'@'
        need(temp.count(sub)==1,'template field '+sub)
        temp=temp.replace(sub,str(v))
    need(not re.search(r'@[A-Z]+@',temp),'unknown field')
    return temp.encode('utf8')
if __name__=='__main__':
    folder=P('release/Lean');folder.mkdir(parents=True,exist_ok=True)
    idx=P('index.csv').read_bytes();s=P('Search.lean.in').read_text()
    for key,d in index(idx).items():
        path=folder/(key+'.lean')
        b=render(s,d)
        if not path.exists() or path.read_bytes()!=b:path.write_bytes(b)
    print('SOURCES_READY',len(list(folder.glob('S*.lean'))))
