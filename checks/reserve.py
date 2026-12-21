"""Exercise the reserve argument. Only the payment test uses floating point."""
from fractions import Fraction as Q
from itertools import product
from math import exp


def mixing():
    lo,hi = 0.5,1
    for _ in range(60):
        t = (lo+hi)/2
        if t*(1-exp(-1/t)) < .5:
            lo=t
        else:
            hi=t
    return (lo+hi)/2


def tilt(b):
    t=THETA
    return 1-t+t*exp((b-1)/t)


THETA=mixing()


def payment():
    # By homogeneity beta = 1. Test also the minimizer in the proof.
    from math import log
    tests = 0
    for k in range(1000):
        a = k / 2000
        b_star = 1 - THETA*log(1-a)
        for b in [i/100 for i in range(201)] + [b_star]:
            M = 8 * (1-2*a)
            B = b*M
            W = M*tilt(b)
            z = 1+(W-M/2)/4
            assert z >= 1-1e-12
            assert a+B/(4*z) <= 1+1e-12
            if b<2:
                assert W <= M/(2-b)+1e-12
            tests += 1
    print("Reserve payment comparisons", tests)


def cap():
    K = Q(6)
    def slope(y):
        return min(Q(1), max(Q(0), 2-2*y/K))
    def psi(y):
        if y < K/2:
            return y
        if y < K:
            return K*Q(3,4) - (K-y)**2/K
        return K*Q(3,4)
    tests = 0
    for i,j in product(range(61),range(-9,10)):
        p,v = Q(i,10),Q(j,10)
        a = max(0, min(K,p+v))
        loss = (p >= K/3) * v*v/K
        assert psi(a)-psi(p) >= slope(p)*v-loss
        tests += 1
    print("Exact cap comparisons",tests)


def perspective():
    tests = 0
    values = [Q(i,4) for i in range(6)]
    D = Q(1,50)
    # The second coordinate may occur at a deep position on one ballot
    # and at an initial position on another.
    def charge(x,y):
        return max(0,1-x-y)/2 + max(0,1-x)**2/(D+y)
    for a,b,c,d in product(values,repeat=4):
        for t in (Q(1,10),Q(1,2),Q(3,4)):
            assert charge(t*a+(1-t)*c,t*b+(1-t)*d) <= t*charge(a,b)+(1-t)*charge(c,d)
            tests += 1
    for R,z,x in product(values,values[1:],values):
        if R<=1:
            assert max(0,R-z-x)<=max(0,R-z)*max(0,1-x)<=R**2/(4*z)*max(0,1-x)
            tests += 1
    # An ordinary mean of a ratio cannot generally replace the ratio of
    # ordinary means, even with a bounded nonnegative multiplier.
    p = [Q(1), Q(1,4)]
    M = [Q(1), Q(0)]
    assert sum(M)/sum(p) > sum(m/y for m,y in zip(M,p))/2
    print("Exact charge, perspective and prefix comparisons",tests)


if __name__ == "__main__":
    assert __debug__
    payment()
    cap()
    perspective()

