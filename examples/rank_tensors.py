"""Construct the lottery in How much of a ballot must stay together?

A small, exact reference implementation. The tally accepts lists of full rankings
of 0,...,m-1, best first. After tallying, charge evaluation uses only joint
rank counts through order d. Enumeration costs grow rapidly with d and m.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import ceil, isqrt


def tally(ballots, d):
    n, m = len(ballots), len(ballots[0])
    assert 1 <= d <= m
    tables = {}
    for size in range(1, d+1):
        for I in combinations(range(m), size):
            counts = Counter(tuple(row[i] for i in I) for row in ballots)
            tables[I] = [(a, F(c, n)) for a, c in counts.items()]
    return m, d, tables


@lru_cache(None)
def polynomial(s):
    """The cosine expansion of the normalized Fejer kernel."""
    out = [F(1, s)] + [F(0)]*(s-1)
    past, current = [1], [1, -2]
    for h in range(1, s):
        future = [0]*(h+2)
        for i, v in enumerate(current):
            out[i] += F(2*(s-h)*v, s*s)
            future[i] += 2*v
            future[i+1] -= 4*v
        for i, v in enumerate(past):
            future[i] -= v
        past, current = current, future
    return tuple(out)


def parameters(m, d):
    log = (2*m-1).bit_length()
    r = 0 if d**4 <= log else isqrt(d)-1
    return r, min(m, (isqrt(m-1)+1)*log)


def charges(data, y):
    m, d, tables = data
    r, J = parameters(m, d)
    result = [F(0)]*m
    for j in range(1, r+1):
        for names, mass in tables[tuple(range(j))]:
            result[names[-1]] += mass*max(F(0), 1-sum(y[a] for a in names))/j
    for j in range(r+1, J+1):
        s = min(d-r, isqrt(1+3*j//4))
        # Each tuple of k earlier slots contributes one ordered product in S^k.
        for k, coeff in enumerate(polynomial(s)):
            for slots in product(range(r, j-1), repeat=k):
                I = tuple(range(r)) + tuple(sorted(set(slots))) + (j-1,)
                for names, mass in tables[I]:
                    R = F(1)-sum(y[a] for a in names[:r])
                    if R <= y[names[-1]]:
                        continue
                    term = mass*coeff*(R-y[names[-1]])/j
                    for slot in slots:
                        z = min(F(1), y[names[I.index(slot)]]/R)
                        term *= 4*z*(1-z)/j
                    result[names[-1]] += term
    return result


def trial(data, scale, rounds):
    """Return a certificate and the probability vector, both exact."""
    m, d, _ = data
    _, J = parameters(m, d)
    w = [1]*m
    sum_y, sum_g = [F(0)]*m, [0]*m
    for _ in range(rounds):
        total = sum(w)
        y = [F(scale*v, total) for v in w]
        for a, value in enumerate(charges(data, y)):
            g = ceil(m*value)
            assert 0 <= g <= m
            sum_y[a] += y[a]
            sum_g[a] += g
            w[a] *= m*m + g
    b = F(max(sum_g), m*rounds) + (F(1, J) if J < m else 0)
    bound = scale + m*b
    return bound, [(v/rounds+b)/bound for v in sum_y]


def lottery(data, rounds=None):
    m = data[0]
    trials = (trial(data, scale, rounds or m**3) for scale in range(1, m+1))
    return min(trials, key=lambda pair: pair[0])  # first mass among price minimizers


def verify(ballots, bound, p):
    """Test all prefix utilities, using the full profile only for validation."""
    m, n = len(p), len(ballots)
    assert sum(p) == 1 and min(p) >= 0
    for a in range(m):
        loss = F(0)
        for row in ballots:
            mass, best = F(0), None
            for j, c in enumerate(row, 1):
                mass += p[c]
                candidate = ((a in row[:j])-bound*mass)/j
                best = candidate if best is None else max(best, candidate)
            loss += best/n
        assert loss <= 0


if __name__ == "__main__":
    votes = [(0,1,2,3,4), (0,2,1,4,3), (1,0,3,4,2),
             (2,3,1,4,0), (2,4,0,3,1), (3,1,4,2,0)]
    for depth in (1, 2, 3, 4):
        cert, probabilities = lottery(tally(votes, depth), rounds=40)
        verify(votes, cert, probabilities)
        print("d", depth, "bound", round(float(cert), 5),
              "lottery", [round(float(x), 5) for x in probabilities])
