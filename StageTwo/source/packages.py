from catalog import *
from combine import certificate_source
def contents(d,template):
    k=d['label']
    return {k+'.lean':render(template,d),
            k+'Proof.lean':certificate_source(k,d['lo'],d['hi'],d['nl'],d['nh']).encode(),
            'RUN.md':f'''# {k} · Direct300

本片的高度范围为 ({d['lo']:,}, {d['hi']:,}]，预期 {d['count']:,} 项。候选位置由 Lean 从头选择。没有预置零点坐标。 
把此 ZIP 和 00-Direct300.zip 放在同一目录。先阅读公共包顶层 AGENT.md，核对两个 SHA-256，再使用固定版本环境。
用 \`python3 00-Direct300.zip {k} --pages 1\` 试跑一页。去掉页数限制处理整片。整片以 SLICE_OK 为准。
{k}.lean 提供候选搜索程序。{k}Proof.lean 使用生成的分段证明和两侧图灵计数界。完整的页证明依赖由公共入口生成。
'''.encode()}
def pack(data):
    buf=io.BytesIO()
    with zipfile.ZipFile(buf,'w') as z:
        for n,b in data.items():
            item=zipfile.ZipInfo(n,(2026,12,19,0,0,0));item.external_attr=0o100644<<16
            z.writestr(item,b,zipfile.ZIP_DEFLATED,compresslevel=6)
    return buf.getvalue()
def check(path,d,template,hash_expected):
    k=d['label'];need(path.name==k+'.zip' and path.is_file() and 0<path.stat().st_size<32768,'expected '+k+'.zip')
    b=path.read_bytes();need(digest(b)==hash_expected,'unexpected input digest '+k)
    files=contents(d,template)
    with zipfile.ZipFile(io.BytesIO(b)) as z:
        need(len(files)==len(z.namelist()) and set(files)==set(z.namelist()),k+' extra or missing member')
        for n,v in files.items():
            need(z.getinfo(n).file_size==len(v) and z.read(n)==v,k+' changed '+n)
    return files
def main():
    x=P('release');s=P('Search.lean.in').read_text();plan=index(P('index.csv').read_bytes())
    for n in ('slices','Proof'): (x/n).mkdir(exist_ok=True,parents=True)
    checks=[];full=[]
    for k,d in plan.items():
        files=contents(d,s)
        need((x/'Lean'/(k+'.lean')).read_bytes()==files[k+'.lean'],'source mismatch '+k)
        p=x/'Proof'/(k+'Proof.lean');p.write_bytes(files[k+'Proof.lean'])
        z=x/'slices'/(k+'.zip');raw=pack(files);z.write_bytes(raw)
        check(z,d,s,digest(raw))
        checks.append(f'{digest(raw)}  slices/{k}.zip\n')
        full.extend([f"{digest(files[k+'.lean'])}  Lean/{k}.lean\n",f"{sha(p)}  Proof/{p.name}\n"])
    (x/'SLICES.sha256').write_text(''.join(checks))
    (x/'LEAN.sha256').write_text(''.join(full))
    (x/'index.csv').write_bytes(P('index.csv').read_bytes())
    print('SLICES_OK',len(plan),sum(z.stat().st_size for z in (x/'slices').glob('*.zip')))
if __name__=='__main__':main()
