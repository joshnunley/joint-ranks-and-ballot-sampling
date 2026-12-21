"""Exact projection bounds, small extremal families, and residue batches."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod


def project(x, I):
    return tuple(x[i] for i in I)


def tables(ballots, d):
    k = len(ballots[0])
    return {I: Counter(project(x,I) for x in ballots) for I in combinations(range(k),d)}


def envelope(T, words):
    return {x:min(t[project(x,I)] for I,t in T.items()) for x in words}


def check(ballots, d, words):
    k = len(ballots[0])
    n = len(ballots)
    U = envelope(tables(ballots,d),words)
    counts = Counter(ballots)
    assert all(U[x]>=count for x,count in counts.items())
    D = sum(U.values())
    assert n <= D and D**d <= n**k
    ov = sum(min(Q(count,n),Q(U[x],D)) for x,count in counts.items())
    assert ov**d * n**(k-d) >= 1
    return ov


def exhaustive():
    tests = 0
    for k,d,n in ((3,2,5),(3,1,4),(4,2,3),(4,3,3)):
        words = list(product(range(2),repeat=k))
        for b in combinations_with_replacement(words,n):
            check(b,d,words)
            tests += 1
    print("Small histograms with repeated ballots",tests)


def residues(q,d):
    k=d+1
    words = list(product(range(q),repeat=k))
    hist = set()
    for a in range(q):
        ballots = [x for x in words if sum(x)%q==a]
        assert check(ballots,d,words)==Q(1,q)
        completed = []
        for x in ballots:
            first = tuple(i*q+j for i,j in enumerate(x))
            rest = tuple(j for j in range(k*q) if j not in first)
            assert frozenset(first) not in hist
            hist.add(frozenset(first))
            completed.append(first+rest)
        T = tables(completed,d)
        if a==0:
            ref = T
        assert T==ref
    print("Disjoint unordered supports",q,d,len(hist))


def polynomials(q,d):
    # q prime, k=q+1 includes infinity
    k=q+1
    points = list(range(q))
    poly = []
    for a in product(points,repeat=d):
        poly.append(tuple(sum(v*x**i for i,v in enumerate(a))%q for x in points)+(a[-1],))
    n=q**d
    assert len(poly)==n
    rest = set(product(points,repeat=k))
    parts = 0
    while rest:
        x = min(rest)
        group = [tuple((u+v)%q for u,v in zip(x,y)) for y in poly]
        assert set(group)<=rest and len(set(group))==n
        T = tables(group,d)
        assert all(len(t)==n and max(t.values())==1 for t in T.values())
        rest.difference_update(group)
        parts += 1
    assert parts==q**(k-d)
    print("Polynomial cosets",q,d,k,parts)


if __name__ == "__main__":
    assert __debug__
    exhaustive()
    for q,d in ((2,2),(3,2),(4,3),(5,2)):
        residues(q,d)
    for q,d in ((3,2),(5,3)):
        polynomials(q,d)

