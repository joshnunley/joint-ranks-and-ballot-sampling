"""Exact finite checks for How much of a ballot must stay together?

Run with standard-library Python 3.9+ and assertions enabled.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial


def kernel(s):
    """Ascending coefficients from (1-T_s(1-2x))/(2s^2 x)."""
    prev, cur = [1], [1, -2]
    for _ in range(1, s):
        out = [0] * (len(cur) + 1)
        for i, v in enumerate(cur):
            out[i] += 2 * v
            out[i + 1] -= 4 * v
        for i, v in enumerate(prev):
            out[i] -= v
        prev, cur = cur, out
    assert cur[0] == 1
    return [F(-v, 2 * s * s) for v in cur[1:]]


@lru_cache(None)
def moment(d, odd, k):
    """Power k of the even or odd measure using the discrete cosine sum."""
    # sin(theta/2)^(2k) = 4^-k sum_h (-1)^h binom(2k,k+h) exp(i*h*theta).
    return F(sum((-1)**(abs(h) + odd * abs(h // d)) * comb(2*k, k+h)
                 for h in range(-k, k+1) if h % d == 0), d * 4**k)


def pi(d, k):
    return moment(d, True, k - 1) if k else F(1)


def nodes():
    for d in range(1, 17):
        poly = kernel(d)
        assert poly[0] == 1 and (d == 1 or poly[1] == F(1-d*d, 3))
        for k in range(d):
            assert moment(d, False, k) == pi(d, k+1)
        assert moment(d, False, d) != pi(d, d+1)
        for odd in [True, False]:
            assert sum(v*moment(d, odd, k) for k, v in enumerate(poly)) == F(1, d*d)
        for l in range(101):
            t = F(l, 100)
            value = sum(v*t**k for k, v in enumerate(poly))
            assert 0 <= value <= 1 and t*value*d*d <= 1
            assert value >= 1 - (d*d-1)*t/3
    print("Polynomial and moment identities for d=1,...,16")


def build(d, b, K, tilted):
    """Explicit elections, name 0 distinguished. One middle place follows the block."""
    delta = F(b, K)
    profile = Counter()
    total = b + K + 1
    actives = set(range(K))
    for k in range(b + 1):
        p0 = sum((-1)**i * comb(b-k, i) * pi(d, k+i) for i in range(b-k+1))
        a = sum((-1)**i * comb(b-k, i) * moment(d, False, k+i-1)
                for i in range(b-k+1)) / K if k else F(0)
        p1 = a*k / F(b, K*d)
        p = (1-delta)*p0 + delta*p1
        at_j = (1-delta)*a + delta*p1/K if tilted else p/K
        assert p >= k*at_j >= 0 and (k != 1 or not tilted or at_j >= (1-delta)/(K*d*d))
        for slots in combinations(range(b), k):
            for names in permutations(actives, k):
                if 0 in names:
                    mass = at_j * F(factorial(K-k), factorial(K-1))
                else:
                    mass = (p-k*at_j) * F(factorial(K-1-k), factorial(K-1))
                if not mass:
                    continue
                unused = actives.difference(names)
                # Integrate over all permutations of filler labels later.
                mass *= F(factorial(k), factorial(K))
                for tail in permutations(range(b+1, total), K-k):
                    order = [-1] * total
                    for i, v in zip(slots, names):
                        order[i] = v
                    for i, v in zip(tail, sorted(unused)):
                        order[i] = v
                    profile[tuple(order)] += mass
    assert sum(profile.values()) == 1
    return profile


def margins(profile, d):
    """-1 is a vacant place, which becomes a uniformly permuted filler."""
    length = len(next(iter(profile)))
    tests = Counter()
    for I in combinations(range(length), d):
        for order, w in profile.items():
            tests[I, tuple(order[i] for i in I)] += w
    return tests


def comparisons(profile):
    H = Counter()
    for order, w in profile.items():
        for u, v in combinations(order, 2):
            H[u, v] += w
    return H


def insert_fillers(profile, K):
    res = Counter()
    for sigma, w in profile.items():
        spaces = range(K, len(sigma))
        for assignment in permutations(spaces):
            labels = iter(assignment)
            res[tuple(next(labels) if a < 0 else a for a in sigma)] += w / factorial(len(spaces))
    return res


def correct(P, Q):
    eps = sum((P-Q).values())
    m = len(next(iter(P)))
    # For comparison between just two profiles any uniform-position law
    # symmetric under reversal can pad the reference.
    newP, newQ = P.copy(), Q.copy()
    for diff, reverse in [(P-Q, False), (Q-P, True)]:
        for order, mass in diff.items():
            for i in range(m):
                shift = order[i:] + order[:i]
                newQ[shift[::-1] if reverse else shift] += mass / m
    for order in [tuple(range(m)), tuple(reversed(range(m)))]:
        for i in range(m):
            newP[order[i:]+order[:i]] += eps/m
    assert sum(newP.values()) == sum(newQ.values()) == 1+2*eps
    assert comparisons(newP) == comparisons(newQ)
    assert margins(newP, 1) == margins(newQ, 1)
    print("Cyclic correction verified on full rankings")


def blocks():
    for d in (1, 2, 3):
        b, K = d+1, d+2
        P, Q = [build(d, b, K, tilt) for tilt in [False, True]]
        change = sum((P-Q).values())
        assert 0 < change <= F(2*b, K*d)
        low, high = margins(P, d), margins(Q, d)
        assert low == high
        diff = sum((margins(P, d+1)-margins(Q, d+1)).values())
        assert diff > 0
        print("d=%d, %d projected cells agree. Total variation %s. Order %d differs." %
              (d, len(low), change, d+1))
        if d == 1:
            correct(insert_fillers(P, K), insert_fillers(Q, K))


def recursion():
    for k in range(1, 80):
        L = F(1, k)
        v, R = L, F(1)
        splits = []
        for j in range((k-1)//2, 0, -1):
            assert 0 <= v < F(1, 2*j)
            splits.append(1/(2*(1-j*v)))
            v = 1/(4*j*(1-j*v))
        x = []
        for s in reversed(splits):
            x.append(R*(1-s))
            R *= s
        y = R/2
        h = 4*L
        tail = [u/(i+1) for i, u in enumerate(x)]
        assert sum(tail) + y*h == 2*v
        assert sum(u*(sum(tail[i:])+y*h) for i, u in enumerate(x)) + h*y*y == v
    print("Initial groups and terminal reward for 79 rational parameters")


def explicit_ballots(g, b, P, spare, a):
    """Return main and comparison ballots with utility prefix lengths.

    Active labels run from 0 to K-1. The other names are fillers, first in
    R equally sized pools, then spare unused by F. Tuples index ballot
    type, permutation and prefix length. No table completion is assumed.
    """
    K, R = g*b, g*g
    m = K+R*P+spare
    groups = [list(range(i*b, (i+1)*b)) for i in range(g)]
    for t in range(b):
        G = [q[t:]+q[:t] for q in groups]
        parts = {}
        for r in range(R):
            front = [K+r*P+(j*b+t) % P for j in range(b)]
            middle = [c for c in range(K, m) if c not in front]
            original = front+middle+sum(G, [])
            base = original[:]
            for h, names in enumerate(G):
                own = original[:]
                i = m-K+h*b
                own[:b], own[i:i+b] = own[i:i+b], own[:b]
                aux = original[:]
                if a in names:
                    j = names.index(a)
                    for row in (own, aux):
                        row[j], row[i+j] = row[i+j], row[j]
                    base = aux
                yield 1, tuple(own), m-K
                block = set(front+names)
                parts[h, r] = [[c for c in reversed(q) if c in block]
                               for q in (aux, own)]
            assert base.index(a) < b
            assert all(c >= K for c in base[:base.index(a)])
            yield 0, tuple(base), 1+base.index(a)
        for c in range(R):
            for row in (0, 1):
                x = sum((parts[h, (c+h) % R][row] for h in range(g)), [])
                occupied = set(x)
                yield 2, tuple(x+[i for i in range(m) if i not in occupied]), m


def prescribed():
    from math import gcd
    profiles = ballots = 0
    for g, b, P, spare in [(2, 2, 3, 0), (2, 3, 4, 1), (2, 4, 7, 3),
                            (2, 5, 6, 2), (3, 2, 3, 4), (3, 3, 4, 0)]:
        K, R = g*b, g*g
        m = K+R*P+spare
        assert P >= b and gcd(P, b) == 1
        H = sum(F(1,j) for j in range(1, b+1))
        bills = [[F(0)]*m for _ in range(3)]
        old = None
        changed = False
        for a in range(K):
            main, total, base = Counter(), Counter(), Counter()
            for kind, vote, length in explicit_ballots(g, b, P, spare, a):
                assert sorted(vote) == list(range(m))
                if kind == 0:
                    base[length] += 1
                    assert vote[length-1] == a
                if kind < 2:
                    main[vote] += 1
                total[vote] += 1
                for name in vote[:length]:
                    bills[kind][name] += F(1, length)
            profiles += 1
            ballots += sum(total.values())
            assert sum(total.values()) == R*b*(g+3)
            assert base == Counter({j: R for j in range(1, b+1)})
            before = comparisons(main)
            observed = (margins(main, 1), margins(total, 1), comparisons(total))
            if old is not None:
                assert observed == old
                changed |= before != first
            else:
                old, first = observed, before
        assert changed  # head-to-head correction really was needed
        assert sum(map(sum, bills)) == K*R*b*(g+3)
        assert set(bills[0][:K]) == {R*H}
        assert max(bills[0][K:]) <= g*(F(b*b, P)+H)
        assert max(bills[1][:K]) <= F(K*R*b, m-K)
        assert max(bills[1][K:]) <= F(K*K*R, m-K)
        assert set(bills[2]) == {F(2*K*R*b, m)}
    print('Prescribed sizes:', profiles, 'profiles,', ballots,
          'full ballots. Exact ranks, comparisons and six column bounds verified.')


if __name__ == "__main__":
    nodes()
    recursion()
    blocks()
    prescribed()
