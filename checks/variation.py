"""Small rational example for the strict gap at a bounded sample ratio.

This tests the conditional-expectation and perturbation calculation, not the
asymptotic choice of group sizes. Cells are prescribed on an equally weighted
space. Wherever unspecified, the remaining labels are conditionally uniform
and independent given the point of that space.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod

# The example needs enough room for all prescribed cells on both copies.
mass, h, groups, j = 120, 3, 2, 10
R = [None, 1, 4, 5, 6, 10, 10, 12, 12, 20, 24]
count = [0]+[mass//r for r in R[1:]]
z = R[2]//2


def structure():
    unused = iter(range(mass))

    def take(size):
        return {next(unused) for _ in range(size)}
    cells = [[] for _ in range(j+1)]
    cells[1] = [{i} for i in range(mass)]
    sources = []
    for _ in range(groups):
        pos, neg = take(z), take(z)
        remainder = take(h-z)
        sources.append(pos | remainder)
        cells[2].extend([pos | neg, remainder | take(R[2]-len(remainder))])
        target = set()
        for i in range(3, j//2+1):
            plus, minus = take(R[i]-z), take(R[i]-z)
            cells[i].extend([pos | plus, neg | minus])
            target |= minus
        cells[j].append(target | take(R[j]-len(target)))
    for i in range(1, j+1):
        assert all(len(cell) == R[i] for cell in cells[i])
        assert len(set().union(*cells[i])) == R[i]*len(cells[i])
    return cells, sources


cells, sources = structure()


def mean(values):
    return sum(values, Q(0))/len(values)


def project(residual, i):
    """Conditional means given A_i, and their expectations at each base point."""
    assigned = set().union(*cells[i])
    other = [r for x, r in enumerate(residual) if x not in assigned]
    avg = mean(other) if other else Q(0)
    values = [mean([residual[x] for x in cell]) for cell in cells[i]]
    values += [avg]*(count[i]-len(values))
    result = [avg]*mass
    for value, cell in zip(values, cells[i]):
        for point in cell:
            result[point] = value
    assert mean(result) == mean(values) == mean(residual)
    return values, result


def baseline(bits):
    residual = [Q(0)]*mass
    for flag, subset in zip(bits, sources):
        for x in subset:
            residual[x] = Q(flag)
    for i in range(2, j):
        values, at_points = project(residual, i)
        residual = [s-t for s,t in zip(residual,at_points)]
        assert mean(residual) == 0
    projected = project(residual, j)[0][:groups]
    answer = Q(z, 2*R[j])*sum(prod(1-Q(z,R[k]) for k in range(3,i+1))
                              for i in range(3, j//2+1))
    assert projected == [flag*answer for flag in bits]
    return answer


def tight_weights(bits, eps):
    """Solve y_i = 1 - i/r_i - E[sum of earlier weights | A_i] at b=1.

    These are formal tight equations. Positivity of the weights is not being
    tested in this illustrative choice of artificial R_i.
    """
    amount = eps*sum(bits)/mass
    factor = 1+amount
    first_weights = [1-Q(R[1])*factor]*mass
    for flag, subset in zip(bits, sources):
        for x in subset:
            first_weights[x] = 1-factor/(Q(1,R[1])+eps*flag/h)
    past = first_weights[:]
    added = sum(eps*flag/mass*mean([first_weights[x] for x in subset])
                for flag, subset in zip(bits, sources))
    for i in range(2, j+1):
        values, at_points = project(past,i)

        def response(x):
            return 1-Q(i,R[i])-(x+added)/factor
        weights = list(map(response,values))
        past = [s+response(t) for s,t in zip(past,at_points)]
        added += amount*mean(weights)
    return weights[:groups]


if __name__ == '__main__':
    assert __debug__
    worst = Q(0)
    for bits in product([0,1],repeat=groups):
        value = baseline(bits)
        for eps in (Q(1,100), Q(1,1000), Q(1,10000)):
            initial = tight_weights(bits,Q(0))
            final = tight_weights(bits,eps)
            for g in range(groups):
                derivative = -bits[g]*value*R[1]**2/h
                error = abs(final[g]-initial[g]-eps*derivative)
                worst = max(worst,error/eps**2)
                assert error <= eps**2
    print('Rank 10 projected residual per active bit', value)
    print('Weight derivative per active bit', -value*R[1]**2/h)
    print('Largest scaled remainder over all four patterns', round(float(worst), 9))
