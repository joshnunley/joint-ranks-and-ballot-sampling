"""Exact small examples for the sampling upper and lower bounds."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod, perm

def polynomial(s):
    # T_s(1-2x) gives the kernel by division by 2s^2 x.
    u = [1]+[0]*s
    v = [1,-2]+[0]*(s-1)
    for _ in range(1,s):
        u,v = v,[2*b-4*c-a for a,b,c in zip(u,v,[0]+v)]
    assert v[0] == 1
    A = [F(-c,2*s*s) for c in v[1:]]
    assert A[0] == 1 and sum(map(abs,A)) <= 7**s
    return A

def signed():
    observations = 0
    for s in range(1,6):
        A = polynomial(s)
        for j,cs in [(1,()), (5,(F(0),F(1),F(3,4))),
                     (11,(F(3,7),F(4,9),F(0),F(1))), (25,(F(1),)*4)]:
            # Empty interval and coefficient bounds also tested beyond the cap.
            x = sum(cs,F(0))/j
            a,b = F(1),1-2*x
            for _ in range(1,s):
                a,b = b,2*(1-2*x)*b-a
            kernel = (1-b)/(2*s*s*x) if x else F(1)
            pop = [c*len(cs)/j for c in cs] or [F(0)]
            total = F(0)
            for seq in product(pop,repeat=s-1):
                estimate = sum(c*prod(seq[:i]) for i,c in enumerate(A))
                assert abs(estimate) <= 7**s
                observations += 1
                total += estimate
            assert total == kernel*len(pop)**(s-1)
            H = sum(F(1,k) for k in range(1,j+1))
            for R,z in product([F(0),F(2,3),F(1)],[F(0),F(1,3),F(1)]):
                X = H*R*(1-z)*total/len(pop)**(s-1)
                assert X/(j*H) == R*(1-z)*kernel/j
    print("Exact ordered sampling paths checked:",observations)

def fresh(m,K,h,k,u):
    # Fix distinguished label 0 and unmarked lists with union of size u.
    # Only this union matters. All compatible active sets have equal likelihood.
    labels = set(range(1,m))
    seen = set(range(1,u+1))
    available = labels-seen
    counts = [Counter(),Counter()]
    for rest in combinations(sorted(available),K-1-u):
        A = seen | set(rest)
        for which,pool in enumerate([A,labels-A]):
            for lists in product(permutations(sorted(pool),h-1),repeat=k):
                counts[which][sum(lists,())] += 1
    support = set(permutations(sorted(available),k*(h-1)))
    assert support
    good = []
    for i,base in enumerate((K-1,m-K)):
        C = counts[i]
        assert sum(C.values()) == len(list(combinations(available,K-1-u)))*perm(base,h-1)**k
        n = sum(C[w] for w in support)
        assert n>0
        good.append({w:F(C[w],n) for w in support})
        bad = 1-F(n,sum(C.values()))
        assert bad <= (F(k*(h-1)*(u+(k-1)*(h-1)),K-1) if i==0
                       else F(k*(k-1)*(h-1)**2,m-K))
    assert good[0] == good[1]
    assert set(good[0].values()) == {F(1,len(support))}
    return len(support)

if __name__ == "__main__":
    signed()
    histories = [(8,5,2,1,2),(8,5,2,2,2),(8,5,2,3,0),
                 (9,6,3,1,3),(9,5,3,2,0),(12,8,3,2,3)]
    print("Common conditional fresh-list support sizes:", [fresh(*x) for x in histories])
    print("All checks passed.")
