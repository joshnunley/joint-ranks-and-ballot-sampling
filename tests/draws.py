"""Finite sample checks. All identities use fractions. Only the comparison
with the illustrative implementation at the end of each path uses floats.
"""
from fractions import Fraction as F
from itertools import combinations,product
from pathlib import Path
from math import isclose
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"examples"))
import ballot_sample as example


def value(J,eta):
    v = F(0)
    for j in range(J,0,-1):
        a = v+eta/(2*j*j)
        # Optimize the concrete quadratic on [0,1] including endpoints.
        candidates = [F(0),F(1)]
        if 1-j*a > 0:
            candidates.append(min(F(1),1/(2*(1-j*a))))
        v = max((1-x)*x/j + a*x*x for x in candidates)
    return v


def solve(q,l,K=1):
    """Find the threshold by testing every possible active subset."""
    m = len(q)
    theta = max(max(q)-K,max((sum(q[i] for i in I)-l)/len(I)
        for r in range(1,m+1) for I in combinations(range(m),r)))
    y = [max(x-theta,F(0)) for x in q]
    assert sum(y) <= l
    y[q.index(max(q))] += l-sum(y)
    assert sum(y)==l and min(y)>=0
    for x,v in zip(q,y):
        assert x-theta <= K and max(x-theta,0)<=v
        assert max(x-theta,0)==v or x-theta==K
    objective = sum(x*v-(v*v/2 if v<=K else K*v-F(K*K,2)) for x,v in zip(q,y))
    dual = l*theta+sum(max(x-theta,F(0))**2 for x in q)/2
    assert objective == dual
    return y,objective


def run(rows,J,l,eta,v):
    T,m = len(rows),len(rows[0])
    q = [F(0)]*m
    ysum = q.copy()
    for row in rows:
        y,prev = solve(q,l)
        z = [F(0)]*m
        for rank,i in enumerate(row[:J],1):
            z[i] = max(F(0),1-sum(y[a] for a in row[:rank]))/rank
        assert all(not u or x+eta*u<=1 for x,u in zip(y,z))
        cost = sum(x*u+eta*u*u/2 for x,u in zip(y,z))
        assert cost<=v
        q = [x+eta*u for x,u in zip(q,z)]
        ysum = [x+u for x,u in zip(ysum,y)]
        assert solve(q,l)[1] <= prev + eta*cost
    beta = v/l+1/(eta*T)+(F(1,J+1) if J<m else 0)
    price = l+m*beta
    out = [(x/T+beta)/price for x in ysum]
    assert sum(out)==1 and min(out)>=0
    return price,out


def check():
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    n = 0
    for m,J,T,l in [(2,1,4,F(1)),(6,2,3,F(2)),(3,3,3,F(2))]:
        rows = [tuple(range(m)),tuple(reversed(range(m))),tuple(range(1,m))+(0,)]
        eta = F(1)
        v = value(J,eta)
        optimized = m*v==l*l
        assert optimized == (m!=3)
        total = [F(0)]*m
        for path in product(rows,repeat=T):
            price,P = run(path,J,l,eta,v)
            altered = [row[:J]+row[J:][::-1] for row in path]
            assert run(altered,J,l,eta,v)==(price,P)
            total = [x+p for x,p in zip(total,P)]
            n+=1
            if optimized:
                p2,w = example.regularized(m,[row[:J] for row in path],J,float(eta))
                assert isclose(w,float(price),rel_tol=1e-12)
                assert all(isclose(float(x),y,rel_tol=1e-12) for x,y in zip(P,p2))
        mean = [x/len(rows)**T for x in total]
        for i in range(m):
            # The adversary can choose a different prefix for each voter,
            # including identical rankings carried by different voters.
            assert sum(max(((i in row[:j])-price*sum(mean[a] for a in row[:j]))/j
                        for j in range(1,m+1)) for row in rows) <= 0
        print("m J T scale",m,J,T,l,"price",price,"optimized",optimized)
    for K in (1,2):
        y,_ = solve([F(9),F(0),F(-2)],F(4),K)
        assert y==[4,0,0]
    print(n,"ordered sample paths and both caps passed")
    print("108 optimized paths compared with the illustrative floating implementation")
    print("Remaining price and welfare comparisons are rational")


if __name__=="__main__":
    check()
