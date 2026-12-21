"""Exact recursion, continued fractions and the precision of the limiting guarantee.

Only the last column of the second table uses an asymptotic approximation.
All brackets for C and the rounding checks for the first table are rational.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F


def convergents(r):
    p0, p1, q0, q1 = map(F, [0, 1, 1, 2])
    for j in range(2, r+1):
        p0, p1 = p1, 2*p1 - F(j-1, j)*p0
        q0, q1 = q1, 2*q1 - F(j-1, j)*q0
    return p0, p1, q0, q1


def fraction(r, terminal):
    a, b, u, v = convergents(r)
    assert b*u-a*v == F(1,r)
    return (b-2*r*terminal*a)/(v-2*r*terminal*u)/2


def backward(r, terminal):
    value = terminal
    for j in range(r, 0, -1):
        assert value <= F(1,2*j)
        value = 1/(4*j*(1-j*value))
    return value


def value(c):
    r = int(4*c*c)
    L = F(1,8)/(c*c)
    if not r:
        return L
    y = backward(r,L)
    assert y == fraction(r,L)
    return y


def dec(x):
    return D(x.numerator)/D(x.denominator)


def check():
    n = 1200
    lo = backward(n,F(0))
    hi = backward(n,F(1,2*n))
    assert lo == fraction(n,F(0)) and hi == fraction(n,F(1,2*n))
    assert 0 < hi-lo < F(1,10**57)
    for r in range(1,70):
        assert backward(r,F(0)) == fraction(r,F(0))
        assert backward(r,F(1,2*r)) == backward(r-1,F(1,2*r))
        assert backward(r,F(1,2*r)) == fraction(r,F(1,2*r))
    with localcontext() as ctx:
        ctx.prec=78
        print("C is bracketed to 57 places in absolute error.")
        print(f"2 sqrt(C) = {2*dec(lo).sqrt():.12f} to displayed precision.")
        print("  c      limiting factor    excess percent")
        for k in (1,2,3,4,5,6,8):
            c=F(k,4)
            v=value(c)
            excess = F(round(10**6*(dec(v/lo).sqrt()-1)),10**6)
            err=F(1,2*10**6)
            assert (1+excess-err)**2 < v/hi <= v/lo < (1+excess+err)**2
            factor=F(round(2*10**6*dec(v).sqrt()),10**6)
            assert (factor-err)**2 < 4*v < (factor+err)**2
            print(f"{dec(c):5.2f}       {dec(factor):.6f}       {100*dec(excess):10.4f}")
        print("  c      exp(8c) (V-C)     expected limit pi e")
        for k in (1,2,4,6,8,10,12,14):
            v=value(F(k))
            y=(D(8)*k).exp()
            assert y*dec(hi-lo)<D('1e-10')
            print(f"{k:3d}        {y*dec(v-lo):.7f}           8.5397342")


if __name__ == "__main__":
    check()
