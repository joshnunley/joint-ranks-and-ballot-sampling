"""Voting from independently sampled rankings. Candidate IDs are 0,...,m-1.

The returned vector is the conditional lottery given the sampled ballots. Input
rows must be sampled uniformly with replacement from one fixed electorate.
The guarantees concern welfare averaged over sampling AND winner randomness.
This illustrative implementation uses floating point for speed.
"""
from math import ceil, floor, fsum, sqrt

def parameters(m, T, J, eta):
    if not (m>=2 and T>=1 and 1<=J<=m and 0<eta<=1):
        raise ValueError("Invalid field, sample size, depth or step")
    v=0.0
    for j in range(J,0,-1):
        a=v+eta/(2*j*j)
        v=a if 2*j*a>=1 else 1/(4*j*(1-j*a))
    lam=sqrt(m*v)
    beta=v/lam + 1/(T*eta) + (1/(J+1) if J<m else 0)
    return lam,beta,lam+m*beta

def choose_step(m,T,J=None):
    J=m if J is None else J
    # Bounded convex search is unnecessary. Every individual step is valid.
    steps=[2**(-k/16) for k in range(16*(T.bit_length()+2)+1)]
    return min(steps,key=lambda step:parameters(m,T,J,step)[2])

def maximizer(scores,lam):
    """Maximize the regularized linear objective with slope capped at one."""
    order=sorted(scores,reverse=True)
    total=0
    for i,v in enumerate(order,1):
        total+=v
        theta=(total-lam)/i
        if i==len(order) or theta>=order[i]:
            break
    theta=max(theta,order[0]-1)
    y=[max(0,v-theta) for v in scores]
    y[scores.index(order[0])]+=lam-fsum(y)
    return y

def validate(m,ballots,J):
    if m<2 or not ballots or not 1<=J<=m:
        raise ValueError("Invalid candidate, sample or rank count")
    for row in ballots:
        if len(set(row[:J]))!=J or any(not 0<=x<m for x in row[:J]):
            raise ValueError("Incomplete or invalid ballot prefix")

def regularized(m,ballots,J=None,eta=None):
    """Return a lottery and the bound on the ratio using expected welfare."""
    T=len(ballots)
    J=m if J is None else J
    validate(m,ballots,J)
    eta=choose_step(m,T,J) if eta is None else eta
    lam,beta,bound=parameters(m,T,J,eta)
    scores=[0.0]*m
    mass=[beta]*m
    for row in ballots:
        y=maximizer(scores,lam)
        for i,x in enumerate(y):
            mass[i]+=x/T
        residual=1.0
        for j,c in enumerate(row[:J],1):
            residual=max(residual-y[c],0.0)
            scores[c]+=eta*residual/j
    return [x/bound for x in mass],bound

def intersections(m,ballots,h=None):
    """Short sample regime. The default h is the asymptotic cutoff.

    With one sample h must be at least ceil(sqrt(m)).
    The same draws are reused across all terms of a mixture.
    """
    T=len(ballots)
    if not T: raise ValueError("Need at least one ballot")
    r=sqrt(m)
    h=(ceil(r) if T==1 else ceil(sqrt(r/T))) if h is None else h
    if not 1<=h<=m: raise ValueError("Invalid harmonic depth")
    if T==1 and h<ceil(r): raise ValueError("One sample needs h at least ceil(sqrt(m))")
    k=h
    while k<r:k*=2
    validate(m,ballots,min(m,k))
    H=fsum(1/j for j in range(1,h+1))
    mass=[0.0]*m
    uniform=sqrt(m*H)/2+r
    for j,c in enumerate(ballots[0][:h],1):
        mass[c]+=sqrt(m*H)/(2*H*j)
    l=0
    k=h
    while k<r:
        delta=1/(l+1)**2
        L=4*(l+1)**4
        t=min(T-1,floor(r/k))
        anchor=ballots[0][k:2*k]
        union=set().union(*(set(row[k:2*k]) for row in ballots[1:t+1]))
        marked=[c for c in anchor if c in union][:L]
        for c in anchor:
            mass[c]+=delta*r/len(anchor)
        uniform+=delta*r
        bonus=20*m/(delta**4*t*k*k)
        if marked:
            for c in marked: mass[c]+=bonus/len(marked)
        else:
            uniform+=bonus
        l+=1
        k*=2
    bound=uniform+fsum(mass)
    return [(v+uniform/m)/bound for v in mass],bound

if __name__=="__main__":
    from random import Random
    random=Random(438)
    for m,T in [(10,10),(100,10),(100,100),(100,1000),(1000,1000)]:
        electorate=[random.sample(range(m),m) for _ in range(25)]
        sample=random.choices(electorate,k=T)
        for rule in [regularized,intersections]:
            q,bound=rule(m,sample)
            assert abs(sum(q)-1)<1e-10 and min(q)>=0
        print(m,T,"regularized bound",round(regularized(m,sample)[1],5))
