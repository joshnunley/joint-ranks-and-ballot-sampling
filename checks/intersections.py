"""Finite checks of sampled-rank rules, in exact arithmetic."""
from fractions import Fraction as F
from itertools import permutations, product, combinations
from math import prod
from random import Random
from collections import Counter

def choose(scores,lam):
    order=sorted(scores,reverse=True)
    for j in range(1,len(order)+1):
        theta=(sum(order[:j])-lam)/j
        if j==len(order) or theta>=order[j]:
            break
    theta=max(theta,order[0]-2)
    y=[max(F(0),s-theta) for s in scores]
    y[scores.index(order[0])]+=lam-sum(y)
    assert sum(y)==lam and min(y)>=0
    for s,v in zip(scores,y):
        if v>0: assert s-min(v,2)==theta
        else: assert s<=theta
    return y

def online():
    rng=Random(27930)
    tests=0
    for m in [4,12,24]:
        for lam in [F(1),F(7,2),F(m+3)]:
            for trial in range(2):
                scores=[F(0)]*m
                budget=2*lam
                for _ in range(75):
                    y=choose(scores,lam)
                    if trial:
                        z=[F(rng.randrange(-4,5),4) if v<1 else F(0) for v in y]
                    else:
                        a=list(range(m))
                        rng.shuffle(a)
                        z=[F(0)]*m
                        residual=F(1)
                        for j,c in enumerate(a,1):
                            residual=max(residual-y[c],F(0))
                            z[c]=residual/j
                    scores=[s+u for s,u in zip(scores,z)]
                    budget+=sum(u*v+u*u/2 for u,v in zip(z,y))
                    assert lam*max(scores)<=budget
                    tests+=1
    print("Regularized update prefixes:",tests)

def probes():
    # Enumerate anchors and probes, allowing arbitrarily dependent positions.
    rng=Random(29220)
    tested=0
    for m,k,t in [(7,1,1),(10,2,1),(16,1,2),(16,2,2)]:
        root={7:F(5,2),10:F(3),16:F(4)}[m] # also test smaller lower bounds
        if t*k>root:continue
        for rep in range(6):
            ballots=[tuple(rng.sample(range(m),k)) for _ in range(9)]
            law=Counter(frozenset(a) for a in ballots)
            p=[F(sum(c in a for a in ballots),len(ballots)) for c in range(m)]
            for delta in (F(1),F(1,2)):
                L=(4/(delta**2)).__ceil__()
                for c in range(m):
                    anchors=[a for a in ballots if c in a and
                             sum(p[j] for j in a[:a.index(c)])<k/(delta*root)]
                    f=F(len(anchors),len(ballots))
                    if f<delta*k/root:continue
                    for a in anchors:
                        chance=F(0)
                        for seq in product(law,repeat=t):
                            pool=frozenset().union(*seq)
                            first=[j for j in a if j in pool][:L]
                            if c in first:
                                chance+=F(prod(law[x] for x in seq),len(first)*len(ballots)**t)
                        assert chance>=delta*t*k/(4*L*root)
                        assert f*chance>=delta**4*t*k**2/(20*root**2)
                        tested+=1
    assert tested>0
    print("Anchor and probe conditional bounds:",tested)

def fresh():
    # Ordered lists, with a fixed hidden favorite and fixed observed union.
    # Compare actual probabilities, including the discount for marked draws.
    N,K=11,6
    labels=set(range(1,N))
    tests=0
    for seen,k in [(0,1),(2,1),(0,2),(2,2),(0,3)]:
        known=set(range(1,seen+1))
        rest=labels-known
        new=Counter()
        ref=Counter()
        for S in combinations(sorted(rest),K-1-seen):
            active=known|set(S)
            for bag,pool in [(ref,active),(new,labels-active)]:
                for row in product(pool,repeat=k):
                    bag[row]+=1
        # Per-list exposure bound (one other name on each marked ballot).
        discount=1-F(seen+k-1,K-1)
        for row in permutations(sorted(rest),k):
            assert discount**k*F(new[row],sum(new.values()))<=F(ref[row],sum(ref.values()))
            tests+=1
    print("Fresh-list likelihood comparisons:",tests)
if __name__=="__main__":
    online()
    probes()
    fresh()

def rule_check():
    from pathlib import Path
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'examples'))
    from ballot_sample import regularized,intersections
    count=0
    for m in (4,9,16):
        electorate=[tuple(range(m)),tuple(reversed(range(m))),
                    tuple(range(1,m,2))+tuple(range(0,m,2))]
        for T in (1,2,4,6):
            for rule,J in [(regularized,m),(regularized,m//2),(intersections,m)]:
                lottery=[0.0]*m
                B=None
                for seq in product(electorate,repeat=T):
                    if rule is regularized:
                        Q,bound=rule(m,seq,J,eta=0.5)
                    else:
                        Q,bound=rule(m,seq)
                    assert min(Q)>=0 and abs(sum(Q)-1)<1e-10
                    if B is None: B=bound
                    assert abs(bound-B)<=1e-10*B
                    for j in range(m): lottery[j]+=Q[j]/(len(electorate)**T)
                # Extremal ordinal utilities are uniform on a prefix of a ballot.
                # For each possible best name, each voter can maximize separately.
                for a in range(m):
                    excess=0.0
                    for ballot in electorate:
                        diff=[(int(c==a)-B*lottery[c]) for c in ballot]
                        excess+=max(sum(diff[:k])/k for k in range(1,m+1))
                    assert excess<=1e-9
                    count+=1
    print("Sample-averaged lottery versus every prefix utility, rival tests:",count)

if __name__=='__main__':rule_check()
