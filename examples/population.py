"""The finite list program, solved exactly on small grids.

Python 3.10+, standard library. Every output includes primal and dual
feasibility checks. Enumerating types is only intended for small grids.
The theorem's uniform error bound need not be useful on these tiny grids.
Run with no arguments for a demonstration.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import lcm


def packing(A, b, c):
    """Bland's simplex rule. Maximize c*x over A*x<=b and x>=0, with b>=0."""
    m, n = len(b), len(c)
    assert min(b)>=0 and all(len(a)==n for a in A)
    t = [[*map(Q,a),*(Q(k==i) for k in range(m)),Q(b[i])] for i,a in enumerate(A)]
    t.append([-Q(x) for x in c]+[Q(0)]*(m+1))
    basis=list(range(n,n+m))
    while True:
        j=next((j for j,x in enumerate(t[-1][:-1]) if x<0),None)
        if j is None: break
        candidates=[(t[i][-1]/t[i][j],basis[i],i) for i in range(m) if t[i][j]>0]
        assert candidates, "unbounded"
        _,_,i=min(candidates)
        t[i]=[a/t[i][j] for a in t[i]]
        for k,row in enumerate(t):
            if k!=i and row[j]:
                t[k]=[a-row[j]*x for a,x in zip(row,t[i])]
        basis[i]=j
    primal=[Q(0)]*n
    for i,j in enumerate(basis):
        if j<n: primal[j]=t[i][-1]
    dual=t[-1][n:n+m]
    dot=lambda u,v:sum(x*y for x,y in zip(u,v))
    assert min(primal+dual)>=0
    assert all(dot(a,primal)<=y for a,y in zip(A,b))
    assert all(dot(a,dual)>=y for a,y in zip(zip(*A),c))
    assert dot(primal,c)==dot(dual,b)==t[-1][-1]
    return t[-1][-1],primal


def profiles(r,K,start):
    """Each position has a type (amount, column load), including zero amounts."""
    def build(j,load,tail):
        if j<start:
            yield tail
            return
        for i in range(int((1-load)*j*K)+1):
            s=Q(i,K)
            if not tail and not s: continue
            u=load+s/j
            yield from build(j-1,u,((s,u),)+tail)
    for j in range(start,r+1):
        yield from build(j,Q(0),())


def columns(types):
    def build(low,used,items):
        for i in range(low,len(types)):
            load=types[i][1]
            if used+load<=1:
                result=items+(types[i],)
                yield result
                yield from build(i,used+load,result)
    return build(0,Q(0),())


def realize(x,rows,names,r,start):
    """Match ports, then cyclically separate edges with identical endpoints."""
    N=lcm(*(a.denominator for a in x))
    entries=defaultdict(list)
    needed=defaultdict(list)
    row_ids=[]
    name_ids=[]
    for typ,a in zip(rows,x):
        for _ in range(int(N*a)):
            v=len(row_ids)
            row_ids.append(typ)
            for j,pair in enumerate(typ):
                entries[pair].append((v,j))
    for typ,a in zip(names,x[len(rows):]):
        for _ in range(int(N*a)):
            i=len(name_ids)
            name_ids.append(typ)
            for pair in typ:
                needed[pair].append(i)
    assert len(row_ids)<=N
    assert Counter({k:len(v) for k,v in entries.items()})==Counter({k:len(v) for k,v in needed.items()})
    shifts=Counter()
    assigned={}
    for pair,ports in entries.items():
        for (v,j),i in zip(ports,needed[pair]):
            shift=shifts[v,i]
            assert shift<r
            shifts[v,i]+=1
            assigned[v,j]=(i,shift)
    loads=Counter()
    gain=Q(0)
    for v,typ in enumerate(row_ids):
        for h in range(r):
            labels=[]
            for j,(s,u) in enumerate(typ):
                assert u==sum(typ[k][0]/(k+start) for k in range(j,len(typ)))
                i,shift=assigned[v,j]
                label=i,(h+shift)%r
                labels.append(label)
                loads[label]+=u
            assert len(set(labels))==len(labels)
            gain+=typ[0][1]
    assert all(value<=1 for value in loads.values())
    cost=sum(max(s for s,u in typ) for typ in name_ids)
    return gain/(r*N),Q(cost,N)


def solve(mu,r,K,profit=False):
    """Compute H_(r,K)(mu), or tail profit starting at two for the plateau."""
    assert r>=1+profit and K>=1 and mu>0
    start=1+int(profit)
    rows=list(profiles(r,K,start))
    incidences=sorted(set(pair for row in rows for pair in row))
    names=list(columns(incidences))
    cost=[max(s for s,u in typ) for typ in names]
    # The remaining list fraction is empty.
    A=[[1]*len(rows)+[0]*len(names), [0]*len(rows)+cost]
    b=[1,mu]
    for pair in incidences:
        line=[row.count(pair) for row in rows]+[-name.count(pair) for name in names]
        A.extend([line,[-x for x in line]])
        b.extend([0,0])
    c=[row[0][1] for row in rows]+[-int(profit)*z for z in cost]
    objective,x=packing(A,b,c)
    realized,payment=realize(x,rows,names,r,start)
    assert realized-profit*payment==objective and payment<=mu
    return objective


def fixed_groups(sizes):
    """Exact mass needed for return one using fixed group multiplicities."""
    h=[Q(1,i) for i in [1,*sizes]]+[Q(0)]
    assert all(a>=b for a,b in zip(h,h[1:]))
    return sum(j*(a-b)*a for j,(a,b) in enumerate(zip(h,h[1:]),1))


if __name__=="__main__":
    assert __debug__
    for mu,expected in [(Q(1,4),Q(1,2)),(Q(2,3),Q(5,6)),(Q(7,8),Q(15,16)),(Q(1),Q(1))]:
        val=solve(mu,2,2)
        print(f"H_(2,2)({mu}) = {val}")
        assert val==expected
    for r,K in ((2,4),(3,2)):
        profit=solve(Q(1),r,K,True)
        print(f"Grid tail profit at r={r}, K={K} equals {profit}")
        assert profit>=Q(1,8)
    mu=fixed_groups([3,7,13,23,38,59,90,134,199,300])
    print("Plateau certificate:",mu, "=",float(mu))
    assert Q(838796,10**6)<mu<Q(838797,10**6)
