"""Small exact tests of the proposed Joint Ranks addition. Python 3.10+."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil


def check(m, d, q, sizes):
    # Use small fixed q and varied multiples for k_i to exercise uneven batches.
    r = d+1
    assert len(sizes) == r and all(s%q==0 for s in sizes)
    starts = [sum(sizes[:i]) for i in range(r)]
    f, L = m-sum(sizes), m//q**d
    assert f>0 and L
    v = F(0)
    fractions = []
    for j in reversed(range(1,r+1)):
        fractions.append((1-2*j*v)/(2-2*j*v))
        v = 1/(4*j*(1-j*v))
    x = []
    for a in reversed(fractions):
        x.append(a*(1-sum(x)))
    D = [sum(x[j]/(j+1) for j in range(i,r)) for i in range(r)]
    assert sum(w*z for w,z in zip(x,D))==v and D[0]==2*v
    M = sum(k*w for k,w in zip(sizes,x))
    B = (M-sum(x))/(f+r)
    weights = [w for k,w in zip(sizes,x) for _ in range(k)]
    classes = set()
    for residue in range(q):
        ballots = Counter()
        counts = Counter()
        for l in range(L):
            for initial in product(range(q),repeat=d):
                z = initial+((residue-sum(initial))%q,)
                top = tuple(s+q*(l%(k//q))+u for s,k,u in zip(starts,sizes,z))
                assert sum(top)%q == residue
                assert frozenset(top) not in classes
                counts.update(top)
                ballots[top+tuple(range(m-f,m))+tuple(c for c in range(m-f) if c not in top)] += 1
        classes.update(frozenset(b[:r]) for b in ballots)
        n = sum(ballots.values())
        assert n==L*q**d
        target = F(0)
        columns = Counter()
        for ballot,mult in ballots.items():
            for c,w in enumerate(weights):
                j = ballot.index(c)
                length = j+1 if j<r else f+r
                for name in ballot[:length]:
                    columns[name] += mult*w/(length*n)
                    if c==name:
                        target += mult*w/(length*n)
        assert target == 2*v
        assert all(columns[c]==B for c in range(m-f,m))
        for i,(s,k) in enumerate(zip(starts,sizes)):
            for c in range(s,s+k):
                assert F(counts[c],n)<=F(1,k)+F(1,q*L)
                assert columns[c]==F(counts[c],n)*(B+D[i])
        ballots[tuple(range(m))]+=m-n
        tables = Counter()
        for b,mult in ballots.items():
            for e in combinations(enumerate(b),d):
                tables[e]+=mult
        if residue==0:
            original = tables
        assert tables==original
    print('Passed',m,'candidates/voters, order',d,'residues',q,'padding',m-n)


if __name__=='__main__':
    assert __debug__
    check(16,2,2,[6,4,2])
    check(23,2,3,[9,6,3])
    check(32,3,2,[10,6,4,2])
    check(35,3,3,[9,6,6,3])
