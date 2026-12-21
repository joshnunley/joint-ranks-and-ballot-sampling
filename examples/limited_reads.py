"""Sample the harmonic rule or the one-random-block lemma in Section 5.

The plan is independent of all ballot answers. draw(positions) requests
one fresh ballot with replacement, returning names in position order.
Positions and candidate labels are zero-based. This example uses floats.
"""
from math import log, sqrt, ceil, floor, fsum
from random import Random


def options(m,T,d):
    if not (m>=2 and T>=1 and 1<=d<=m):
        raise ValueError('Invalid number of candidates, draws, or positions')
    root=sqrt(m)
    def harmonic(h):
        return sqrt(m*fsum(1/j for j in range(1,h+1)))
    h=ceil(root)
    first=harmonic(h)
    candidates=[(first+root,h,(),0,0,(root+first/2,first/2,0.,0.))]
    if T>1:
        M=sqrt(m*log(m))
        u=min(d,ceil(sqrt(root/T)*log(m)))
        t=min(T-1,floor(M/u))
        h=ceil(u*log(m)**2)
        if t and h<root and h>=u:
            blocks=[]
            k=h
            while k<root:
                blocks.append(k)
                k*=2
            b=len(blocks)
            # Apply the lemma with G = log(m), A >= b and t*u <= A*sqrt(m/G).
            G=log(m)
            A=max(b,t*u/sqrt(m/G))
            delta=max((M/(t*u*u))**.25,G**(-.25),sqrt(4*A*A*u/(h*G)))
            if delta<=1 and k<=m and b<=2*log(m):
                first=harmonic(h)
                assert 4*A*A*u <= h*G*delta**2*(1+1e-12)
                masses=(first/2+root+2*delta*M,first/2,delta*M,4*A*A*m/(delta**2*t*u*u*G))
                candidates.append((fsum(masses),h,tuple(blocks),u,t,masses))
    return candidates


def vote(m,T,d,draw,rng,force_blocks=False):
    available=options(m,T,d)
    bound,h,blocks,u,t,masses=available[-1] if force_blocks else min(available)
    mode=rng.choices(range(4),weights=masses)[0]
    if mode==0:
        return rng.randrange(m),bound
    if mode==1:
        j=rng.choices(range(h),weights=[1/(i+1) for i in range(h)])[0]
        return draw([j])[0],bound
    k=rng.choice(blocks)
    if mode==2:
        return draw([rng.randrange(k,2*k)])[0],bound
    queries=[sorted(rng.sample(range(k,2*k),u)) for _ in range(t+1)]
    anchor=draw(queries[0])
    seen={x for Q in queries[1:] for x in draw(Q)}
    return next((x for x in anchor if x in seen),rng.randrange(m)),bound


if __name__=='__main__':
    rng=Random(74310)
    for m,T,d in [(10,1,1),(10**6,17,3),(10**9,10**3,8),(10**10,1000,30)]:
        count=[0,0]
        def draw(positions):
            assert 1<=len(positions)<=d and len(set(positions))==len(positions)
            assert all(0<=i<m for i in positions)
            count[0]+=1
            count[1]=max(count[1],len(positions))
            shift=rng.randrange(m)
            return [(i+shift)%m for i in positions]
        for j in range(50):
            count[0]=0
            w,bound=vote(m,T,d,draw,rng,force_blocks=j%2)
            assert 0<=w<m and count[0]<=T and bound>=1
        if m==10**10:
            # The intersection contribution can have very small lottery mass.
            # Exercise its full query plan directly for this budget check.
            class IntersectionBranch(Random):
                def choices(self, population, weights=None, **kwargs):
                    return [3]
            count[0]=0
            w,bound=vote(m,T,d,draw,IntersectionBranch(75),force_blocks=True)
            assert 0<=w<m and count[0]<=T and count[1]==d
        print('Read budget passed',m,T,d,'available strategies',len(options(m,T,d)))
