"""Exact checks of the pilot estimator and the moment perturbation.

Uses moment() and kernel() in rank_tensors.py. No numerical integration,
random sampling, external data or nonstandard packages.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from rank_tensors import kernel, moment


def elevate(c, n):
    assert len(c) <= n+1
    return [sum(a*Q(comb(i, j), comb(n, j)) for j, a in enumerate(c) if j <= i)
            for i in range(n+1)]


def evaluate(c, x):
    return sum(a*x**j for j, a in enumerate(c))


def coefficients():
    cases = 0
    for s in range(1, 16):
        P = kernel(s)
        for n in {s, 2*s, 3*s+2}:
            A = elevate(P, n)
            B = elevate([Q(0)]+P, n+1)
            assert all(b == Q(j+1, n+1)*a for j, (a, b) in enumerate(zip(A, B[1:])))
            for x in [Q(0), Q(1,13), Q(2,3), Q(1)]:
                probs = [comb(n, i)*x**i*(1-x)**(n-i) for i in range(n+1)]
                assert sum(p*a for p, a in zip(probs, A)) == evaluate(P, x)
                assert sum(p*Q(1,(i+1)**2) for i,p in enumerate(probs)) <= 4/(1+n*x)**2
                cases += 1
    print(cases, 'exact Bernstein evaluations and coefficient identities')


def shared_probes():
    k, u, n, s = 3, 2, 3, 3
    P = kernel(s)
    A = elevate(P, n)
    assert min(A) < 0
    probes = list(product(range(1, 2*k+1), repeat=n))
    draws = list(combinations(range(k+1, 2*k+1), u))
    for seen in ({1,4,5,6}, {2,3,4,6}, {5}, {1,2,3}, set()):
        for j in range(k+1, 2*k+1):
            y = Q(j-3, 4)
            earlier = {i for i in seen if i < j}
            x = Q(len(earlier), 2*k)
            value = square = Q(0)
            for draw, probe in product(draws, probes):
                count = sum(i in earlier for i in probe)
                z = (Q(k, u*j)*(1-y)*A[count] if j in seen and j in draw else Q(0))
                value += z
                square += z*z
            target = (1-y)*evaluate(P,x)/j if j in seen else Q(0)
            assert value == target*len(draws)*len(probes)
            moment2 = sum(comb(n,i)*x**i*(1-x)**(n-i)*A[i]**2 for i in range(n+1))
            prediction = Q(k,u*j*j)*(1-y)**2*moment2 if j in seen else Q(0)
            assert square == prediction*len(draws)*len(probes)
    print('All probe words and all anchor pairs, five pilot sets, exact first and second moments')


def mask(mom, i, total):
    return sum((-1)**j * comb(total-i, j) * mom[i+j] for j in range(total-i+1))


def multiply(a,b):
    out = [Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] += x*y
    return out


def alternating(coef,s):
    """Compute the grid discrepancy directly by Laurent coefficients."""
    total = Q(0)
    for k,c in enumerate(coef):
        for j in range(s,k+1,2*s):
            total += Q(4*(-1)**j*comb(2*k,k+j),s*4**k)*c
    return total


def tapered(s, h, d):
    W = multiply(kernel(h),kernel(h))
    assert len(W) <= s and W[0] == 1
    mu,nu = [[sum(x*moment(s,odd,k+j) for j,x in enumerate(W))
              for k in range(d+1)] for odd in [True,False]]
    assert mu[0] == nu[0] and 0 < mu[0] <= Q(1,s)
    assert 0 < sum(x*(moment(s,True,j-1) if j else 1) for j,x in enumerate(W)) <= 1
    eta = [Q(0)]*(d+2)
    for i in range(d):
        f = [Q(0)]*i+[Q((-1)**j*comb(d-1,i)*comb(d-1-i,j)) for j in range(d-i)]
        diff = (mask(nu,i,d-1)-mask(mu,i,d-1))*comb(d-1,i)
        assert diff == alternating(multiply(f,W),s)
        x = Q(i+1,d+1)
        mass = abs(diff)/evaluate(f,x)
        for j in range(d+2):
            eta[j] += mass*x**(j-1)
    for l in (0, 3, 17):
        # l=0 for one-sided domination. A positive l tests a common repair.
        normal = 1+max(l,1)*eta[0]
        left = [(x+max(l,1)*y)/normal for x,y in zip(mu,eta[1:])]
        right = [(x+l*y)/normal for x,y in zip(nu,eta[1:])]
        assert 0 < right[0] <= left[0] <= 1
        assert mask(right,0,d-1) >= Q(1,s*s)/normal
        b, K = d+3, 7*(d+3)+2
        delta = Q(b,K)
        total = error = absent = Q(0)
        for i in range(d+1):
            visible_a = mask(right,i-1,d-1) if i else Q(0)
            visible_b = mask(left,i-1,d-1) if i else Q(0)
            assert min(visible_a,visible_b) >= 0
            if l:
                assert l*abs(visible_a-visible_b) <= visible_b
            else:
                assert visible_a <= visible_b
            p0 = mask([Q(1)]+left,i,d)
            p1 = (i*visible_a+(b-d)*mask(right,i,d))/(b*right[0])
            full = (1-delta)*p0+delta*p1
            total += comb(d,i)*full
            ref = (1-Q(i,K))*full
            alt = full - Q(i,K)*((1-delta)*visible_a+delta*p1)
            assert min(alt,ref) >= 0
            if l:
                assert l*(K-d)*abs(alt-ref) <= d*ref
            else:
                assert ref <= alt <= ref/(1-Q(d,K))
            absent += comb(d,i)*abs(alt-ref)
            error += comb(d,i)*Q(i,K)*(1-delta)*abs(visible_a-visible_b)
        assert total == 1
        assert absent == error
        if not l:
            assert absent == (1-delta)*d*(left[0]-right[0])/K
    return 3*(d+1)


if __name__ == '__main__':
    assert __debug__
    coefficients()
    shared_probes()
    tests = [(3,1,6),(5,2,8),(7,3,12),(9,4,15),(13,5,17),(13,3,35),(16,6,41)]
    print(sum(tapered(*case) for case in tests), 'tapered likelihood checks at (s,h,d) =', tests)
