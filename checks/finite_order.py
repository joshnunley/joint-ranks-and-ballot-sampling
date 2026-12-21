"""Finite field, marginal and welfare checks for the dyadic voter construction."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm, prod


def weights(nodes):
    raw=[1/prod(abs(x-y) for y in nodes if y!=x) for x in nodes]
    denom=sum(w/x for w,x in zip(raw[1::2],nodes[1::2]))
    nu=[Q(0) if i%2 else w/denom for i,w in enumerate(raw)]
    mu=[Q(0) if i%2==0 else w/denom for i,w in enumerate(raw)]
    pi=[m/x if i else Q(0) for i,(m,x) in enumerate(zip(mu,nodes))]
    assert sum(pi)==1 and 0<sum(mu)==sum(nu)<=1
    for j in range(len(nodes)-1):
        assert sum((m-n)*x**j for m,n,x in zip(mu,nu,nodes))==0
    return pi,mu,nu


def mul(x,y,poly):
    q=1<<(poly.bit_length()-1)
    z=0
    while y:
        if y&1: z^=x
        y >>= 1
        x <<= 1
        if x&q: x^=poly
    return z


def binary_extension():
    # One F_2 constant term, two F_4 coefficients, observe one coordinate.
    rows=[]
    for a,b,c in product(range(2),range(4),range(4)):
        rows.append(tuple((a^mul(x,b,7)^mul(mul(x,x,7),c,7))&1 for x in range(4)))
    for t in combinations(range(4),3):
        freq=Counter(tuple(row[i] for i in t) for row in rows)
        assert len(freq)==8 and min(freq.values())==4
    print("All triples uniform in the 32-row binary extension example")


def dyadic():
    for d in range(2,9):
        # Any distinct grid works for the exact identities.
        weights([Q(i*i,128) for i in range(d+1)])
    nodes=[Q(0),Q(1,4),Q(1,2)]
    pi,mu,nu=weights(nodes)
    rho=Q(1,2)
    z=sum(mu)
    ref=[(1-rho)*p+rho*n/z for p,n in zip(pi,nu)]
    coin=(1-rho)*z/2
    q,J,b=32,8,3
    # GF(32) with x^5+x^2+1. Each of three groups has eight active
    # members and one filler in this example of a single round.
    rows=[tuple(a^mul(x,c,37) for x in range(b)) for a,c in product(range(q),repeat=2)]
    for i,j in combinations(range(b),2):
        assert len({(r[i],r[j]) for r in rows})==q*q
    den=lcm(*(f.denominator for r in ref for f in [r,r*coin,r*(1-coin)]))
    base=None
    for target in [None,(0,1),(1,2),(2,6)]:
        profile=Counter()
        mark=0
        for h,p in enumerate(nodes):
            for increment,weight in [(False,1-coin),(True,coin)]:
                mass=ref[h]*weight*den
                assert mass.denominator==1
                lookup=[]
                for j in range(b):
                    freq=[p/J]*J
                    if target and j==target[0]:
                        if h%2: freq[target[1]]=0
                        elif increment: freq[target[1]]+=2/(J*rho)
                    freq.append(1-sum(freq))
                    assert min(freq)>=0 and all((q*a).denominator==1 for a in freq)
                    lookup.append([i for i,f in enumerate(freq) for _ in range(int(f*q))])
                for row in rows:
                    top=tuple(lookup[j][a] for j,a in enumerate(row))
                    if target and not h and top[target[0]]==target[1]:
                        assert all(a==J for j,a in enumerate(top) if j!=target[0])
                        mark+=int(mass)
                    profile[top]+=int(mass)
        n=den*q*q
        assert sum(profile.values())==n
        if target: assert Q(mark,n)==(1-rho)*nu[0]/J
        # Verify every pair of absolute positions after deterministic completion.
        counts=Counter()
        for top,count in profile.items():
            order=[j*(J+1)+a for j,a in enumerate(top)]
            order.extend(i for i in range(b*(J+1)) if i not in order)
            assert sorted(order)==list(range(b*(J+1)))
            for (i,a),(j,c) in combinations(enumerate(order),2):
                counts[i,j,a,c]+=count
        if base is None: base=counts
        else: assert counts==base
    print("Common electorate:",n,"voters per experiment. Ordered rank-pair cells:",len(base))
    print("Marked events:",mark,"per selected rival. All conditional counts agree.")


if __name__=="__main__":
    assert __debug__
    binary_extension()
    dyadic()
