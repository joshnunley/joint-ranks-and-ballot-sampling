"""Exact checks of partial prefix reads, adaptive paths, and thinning inequalities.

Only synthetic, small elections are used. Python 3.10+ standard library.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import perm
from functools import lru_cache


@lru_cache(None)
def row(A, L, h, p, s, reference):
    # a = 0. Generate the full prefix and project to the first s slots.
    # Exchangeability gives the same law at any s distinct positions.
    out = Counter()
    outside = tuple(i for i in range(L) if i not in A)
    for switch in (0, 1):
        if reference:
            pool = outside if switch else A
            def generate():
                yield from permutations(pool, h)
            size = perm(len(pool), h)
        elif switch:
            def generate():
                for z in permutations(outside, h-1):
                    for j in range(h):
                        yield z[:j]+(0,)+z[j:]
            size = h*perm(len(outside), h-1)
        else:
            def generate():
                yield from permutations(A[1:], h)
            size = perm(len(A)-1,h)
        for prefix in generate():
            z = prefix[:s]
            kind = 'V' if 0 in z else ('H' if switch else 'O')
            out[z,kind] += (p if switch else 1-p)/size
    assert sum(out.values()) == 1
    return out


def adaptive_paths():
    # A decision tree interleaves two rows. If the first names coincide,
    # inspect row 2 first. Extend the other row only on an answer-dependent test.
    L,K,h = 8,5,2
    p = Q(1,10)
    laws = [Counter(),Counter()]
    for rest in combinations(range(1,L),K-1):
        A = (0,)+rest
        for ref in (0,1):
            pairs = row(A,L,h,p,h,ref)
            for ((x,i),a),((y,j),b) in product(pairs.items(),repeat=2):
                # Reconstruct whether invisible rows were marked or ordinary.
                if ref:
                    marked = (i=='H',j=='H')
                else:
                    marked = (i!='O',j!='O')
                change = x[0]==y[0]
                other = y[1] if change else x[1]
                xx = x[:1] if change and other%2 else x
                yy = y[:1] if not change and other%2 else y
                if (x[0]+y[0])%3==0:
                    xx,yy=x[:1],y[:1]
                kinds = tuple('V' if 0 in z else ('H' if t else 'O')
                              for z,t in zip((xx,yy),marked))
                laws[ref][xx,yy,kinds] += a*b
    a,b = laws
    assert sum(a.values())==sum(b.values())==35
    seen=Counter()
    for path,prob in a.items():
        x,y,kinds = path
        seen[kinds]+=1
        if 'V' in kinds and set(x).intersection(y)-{0}:
            continue
        # Compare the two path laws. For each visible companion the
        # reference must avoid earlier companions and all ordinary names.
        ratio=Q(1)
        forbidden=len(set(c for z,i in zip((x,y),kinds) if i=='O' for c in z))
        for z,i in zip((x,y),kinds):
            s=len(z)
            if i=='V':
                ratio *= p*K/(h*(1-p))
                ratio *= Q(perm(K-1,s-1),perm(K-1-forbidden,s-1))
                forbidden+=s-1
            elif i=='H':
                ratio *= 1-Q(s,h)
            else:
                ratio *= Q(K,K-s)
        assert prob<=b[path]*ratio
    assert len(seen)==9
    print('Adaptive two-row tree, all 9 type pairs,',len(a),'auxiliary paths')


def thinning():
    cases=0
    for k in range(2,9):
        for u in range(1,k+1):
            for i in range(1,k):
                # Position i is the rival. Enumerate conditional anchor samples.
                events=[set(s) for s in combinations(range(k),u) if i in s]
                assert all(Q(sum(j in e for e in events),len(events))<=Q(u,k)
                           for j in range(i))
                for t in (1,2,5,11):
                    for p in (Q(1,50),Q(1,7),Q(1,2),Q(1)):
                        x=p*u/k
                        assert 1-(1-x)**t >= min(1,t*x)/Q(2)
                        cases+=1
    print('Thinned list inclusion and probe inequalities,',cases,'cases')


def suffix():
    for L,h,s in [(8,2,2),(10,3,4),(11,4,5)]:
        ratio=Q(perm(L,s),perm(L-h,s))
        assert ratio <= (1-Q(h,L-s))**(-s)
    print('Suffix density comparison passed')


if __name__=='__main__':
    assert __debug__
    adaptive_paths()
    thinning()
    suffix()
