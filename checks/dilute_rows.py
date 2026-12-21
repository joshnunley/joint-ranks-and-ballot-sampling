"""Two small diluted rows. Exact enumeration of the augmented likelihood ratio.

An unobserved location is available on each ballot. Compare adaptive sampling
with simulation from two prefetched names. All numerical work is rational.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import perm

L, K, h, d = 7, 4, 3, 2
rho = Q(1, 4)
alpha = Q(1, 16)
p = alpha * h * rho / K
a = 0


def prefixes(A, ref):
    """Enumerate all h slots before reading anything."""
    background = tuple(i for i in range(L) if i not in A)
    ordinary = A if ref else A[1:]
    result = Counter()
    for pattern in product((0, 1), repeat=h):
        k = sum(pattern)
        unit = ((1-p) * rho**k * (1-rho)**(h-k)
                / (perm(len(ordinary), k)*perm(len(background), h-k)))
        for active in permutations(ordinary, k):
            for other in permutations(background, h-k):
                choices = (iter(other), iter(active))
                result[tuple(next(choices[i]) for i in pattern), False] += unit
    if ref:
        for names in permutations(background, h):
            result[names, True] += p / perm(len(background), h)
    else:
        for j in range(h):
            for names in permutations(background, h-1):
                full = names[:j]+(a,)+names[j:]
                result[full, True] += p / (h*perm(len(background), h-1))
    assert sum(result.values()) == 1
    return result


def expose(A, law, positions):
    out = Counter()
    for (row, marked), probability in law.items():
        names = tuple(row[i] for i in positions)
        kind = 'V' if a in names else 'H' if marked else 'O'
        flags = tuple(x in A for x in names) if kind == 'O' else ()
        out[names, kind, flags] += probability
    return out


def adaptive(A, law, prefetched):
    # One name at a specified index. Extend this row after observing
    # the other row. The choice of which slot to read depends on both.
    out = Counter()
    for (row, _), probability in law.items():
        for first in range(h):
            for other in range(L):
                first_read = row[0 if prefetched else first]
                extend = (other+first_read) % 3
                second = (first+1+int(extend == 2)) % h
                answer = row[1 if prefetched else second] if extend else None
                out[first, other, first_read, answer] += probability
    return out


@lru_cache(None)
def avoid(n_active, n_back, fresh, ref):
    # d=2, so each newly exposed entry sits on its own visible row.
    if not fresh:
        return Q(1)
    chance = rho if ref else Q(0)
    result = Q(0)
    if n_active < K-1 and chance:
        result += (chance*(1-Q(n_active, K-1))
                   * avoid(n_active+1, n_back, fresh-1, ref))
    if n_back < L-K:
        result += ((1-chance)*(1-Q(n_back, L-K))
                   * avoid(n_active, n_back+1, fresh-1, ref))
    return result


def ratio(path):
    used = [set(), set()]
    types = Q(1)
    fresh, forced = 0, 0
    for i, (names, kind, flags) in enumerate(path):
        if kind == 'O':
            types *= Q(K, K-sum(flags))
            for x, f in zip(names, flags):
                used[f].add(x)
        elif kind == 'H':
            types *= 1-Q(d, h)
            used[0].update(names)
        else:
            types *= alpha / (1-p)
            companion, = (x for x in names if x != a)
            if companion in path[1-i][0]:
                forced += 1
                used[0].add(companion)
            else:
                fresh += 1
    assert used[0].isdisjoint(used[1])
    counts = len(used[1]), len(used[0]), fresh
    change = avoid(*counts, False)/avoid(*counts, True)
    return types * change / (1-rho)**forced, forced, fresh


def check():
    pair = [Counter(), Counter()]
    for tail in combinations(range(1, L), K-1):
        A = (a,)+tail
        for ref in (False, True):
            law = prefixes(A, ref)
            read = expose(A, law, (0, 1))
            for P in permutations(range(h), d):
                assert expose(A, law, P) == read
            if tail == (1, 2, 3):
                assert adaptive(A, law, False) == adaptive(A, law, True)
            for (x, px), (y, py) in product(read.items(), repeat=2):
                pair[ref][x,y] += px*py
    assert sum(pair[0].values()) == sum(pair[1].values()) == 20
    scenarios = Counter()
    for path, mass in pair[0].items():
        bound, forced, fresh = ratio(path)
        scenarios[forced, fresh] += 1
        assert mass <= pair[1][path]*bound
        if not forced:
            assert mass == pair[1][path]*bound
    assert (2, 0) in scenarios and (1, 0) in scenarios and (0, 2) in scenarios
    print('Dilution, all compatible sets, adaptive reads and likelihood checked')
    print(len(pair[0]), 'augmented paths, (forced, fresh) counts', sorted(scenarios.items()))


if __name__ == '__main__':
    assert __debug__
    check()
