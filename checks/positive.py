"""Test the positive product lottery on finite rational distributions.

The polynomial calculations and finite products are exact. Only the two
comparisons with an exponential function use floating point tolerances.
"""
from fractions import Fraction as Q
from reserve import THETA, tilt
from itertools import combinations, product
from math import comb, prod
from many_draws import elevate, evaluate, kernel


def scores(v, x):
    b=evaluate(kernel(v),x)
    a=evaluate(kernel(v//2),x)/2
    c=1/(v*v*x)
    assert c*(2*a-b)==a*a
    return b,a,c


def budget():
    count=0
    for v in (2,4,6,8,12):
        for xx in combinations([Q(i,12) for i in range(1,13)],3):
            probs=(Q(1,6),Q(1,3),Q(1,2))
            b,a,c=[sum(w*z for w,z in zip(probs,vec))
                   for vec in zip(*(scores(v,x) for x in xx))]
            assert 0 <= b <= 2*a and c*(2*a-b)>=a*a
            for r in (0,a/10,a/2,a,a*2,c*3):
                val=0. if not r else float(r)*tilt(float(2+(b-2*a)/r))
                assert float(b+2*(r-a)) <= val+1e-12
                assert val <= float(c)+tilt(2)*float(max(0,r-a))+1e-12
                count+=1
    print("Double-angle identities and budget comparisons:",count)


def factors():
    tests=0
    for v,n,N in ((2,3,5),(4,5,4),(6,8,3)):
        z=elevate(kernel(v),n)
        a=[t/2 for t in elevate(kernel(v//2),n)]
        r=1+max(abs(i-2*j) for i,j in zip(z,a))
        # The product identities are algebraic in theta. Use a rational
        # approximation for the exact path calculation.
        theta=Q(THETA).limit_denominator(1000)
        values=[1+(1+(i-2*j)/r)/(N*theta) for i,j in zip(z,a)]
        assert min(values)>0
        for x in (Q(1,21),Q(1,5),Q(4,7),Q(1)):
            pi=[comb(n,j)*x**j*(1-x)**(n-j) for j in range(n+1)]
            b0,a0,_=scores(v,x)
            assert sum(p*h for p,h in zip(pi,values))==1+(1+(b0-2*a0)/r)/(theta*N)
            mean=second=clipped=Q(0)
            for path in product(range(n+1),repeat=N):
                p=prod(pi[j] for j in path)
                val=r*(1-theta+theta*prod(values[j] for j in path))
                mean+=p*val
                second+=p*val**2
                clipped+=p*min(3*r,val)
                tests+=1
            u=(1+(1+(b0-2*a0)/r)/(theta*N))**N
            v2=sum(p*h**2 for p,h in zip(pi,values))**N
            assert mean==r*(1-theta+theta*u)
            assert second==r**2*((1-theta)**2+2*(1-theta)*theta*u+theta**2*v2)
            assert 0<=mean-clipped<=second/(3*r)
    print("Exact positive product paths:",tests)


def through_current():
    b=7
    tests=0
    for flags in product(range(2),repeat=b):
        for j in range(1,b+1):
            if flags[j-1]==0: continue
            x=Q(sum(flags[:j]),b)
            n=5
            law=[Q(comb(n,i))*x**i*(1-x)**(n-i) for i in range(n+1)]
            recip=sum(p/(i+1) for i,p in enumerate(law))
            assert 1/(1+n*x)<=recip<=1/((n+1)*x)
            for v in (2,4):
                hi=elevate(kernel(v),n)
                lo=elevate(kernel(v//2),n)
                b0,a0,_=scores(v,x)
                assert sum(p*e for p,e in zip(law,hi))==b0
                assert sum(p*e for p,e in zip(law,lo))==2*a0
                tests+=1
    print("Inclusive probe and reciprocal checks:",tests)


if __name__=="__main__":
    assert __debug__
    budget()
    factors()
    through_current()
