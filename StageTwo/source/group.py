def group(stencils,limit):
    indices=[-1]*len(stencils)
    groups=[]
    for j,(m,data) in sorted(enumerate(stencils),key=lambda v:v[1][0]):
        if not groups or groups[-1][0]+len(groups[-1][1])<m or m+len(data)>groups[-1][0]+limit:
            groups.append((m,[]))
        i,table=groups[-1]
        for k,z in enumerate(data):
            v=m-i+k
            if v==len(table):
                table.append(z)
            else:
                assert v<len(table) and z==table[v]
        indices[j]=len(groups)-1
    assert min(indices)>=0
    bins=[]
    for g in groups:
        if not bins or sum(len(v[1]) for v in bins[-1])+len(g[1])>limit:
            bins.append([])
        bins[-1].append(g)
    return bins,indices
