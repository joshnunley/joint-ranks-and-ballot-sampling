"""Independent exact ballot-side checks for the table implementation.

The input code computes polynomial coefficients and expands the powers
as ordered tuples of positions, based only on counts. Here we use full
ballots, evaluate the kernel by the two-step recurrence in Lean and run
an independent rational update. This is a regression test.
"""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "examples"))
import rank_tensors as rt


def schedule(m,d):
    bits = next(k for k in range(2*m+1) if 2**k >= 2*m)
    r = 0 if d**4 <= bits else max(x for x in range(d+1) if x*x <= d)-1
    J = min(m, bits * next(k for k in range(m+1) if k*k >= m))
    assert 0 <= r < d <= m and r < J <= m
    return r,J


def kernel(s,p):
    old,v = F(0),F(1)
    for _ in range(1,s):
        old,v = v,2+(2-4*p)*v-old
    return v/(s*s)


def row_charge(row,d,y):
    m = len(row)
    r,J = schedule(m,d)
    assert sorted(row) == list(range(m)) and min(y) >= 0
    result = [F(0)]*m
    R = max(F(0),1-sum((y[i] for i in row[:r]),F(0)))
    S = F(0)
    initial = later = F(0)
    suffix = F(1,J) if J < m else F(0)
    for j,a in enumerate(row,1):
        Y = sum(y[i] for i in row[:j])
        short = max(1-Y,F(0))/j
        if j <= r:
            result[a] = short
            initial += min(y[a],max(1-Y+y[a],F(0))) * short
        elif j <= J and R > 0:
            z = min(y[a]/R, F(1))
            c = 4*z*(1-z)
            s = max(t for t in range(d-r+1) if 4*t*t <= 4+3*j)
            assert r+s <= d and 0 <= S <= j and 0 <= c <= 1
            P = kernel(s,S/j)
            result[a] = (R-y[a] if y[a] < R else F(0))*P/j
            later += R**2*c*P/(4*j)
            S += c
        assert 0 <= result[a] <= 1 and short <= result[a]+suffix
        # Uniform initial segments span all sorted unit-sum utilities.
        if m <= 12:
            paid = F(0)
            for k,i in enumerate(row,1):
                paid += y[i]
                assert ((j <= k)-paid)/k <= result[a]+suffix
    assert sum(x*b for x,b in zip(y,result)) == initial+later
    return result


def direct(votes,d,y):
    rows = [row_charge(row,d,y) for row in votes]
    means = [sum(col,F(0))/len(votes) for col in zip(*rows)]
    assert means == rt.charges(rt.tally(votes,d),y)
    return means


def trial(votes,d,scale,T):
    m = len(votes[0])
    _,J = schedule(m,d)
    w = [F(1)]*m
    measures = [F(0)]*m
    gains = [F(0)]*m
    for _ in range(T):
        y = [scale*wi/sum(w) for wi in w]
        expected = direct(votes,d,y)
        for a,v in enumerate(expected):
            g = F(ceil(m*v),m)
            assert 0 <= v <= g <= v+F(1,m) and g <= 1
            w[a] *= 1+g/m
            measures[a] += y[a]
            gains[a] += g
    b = max(gains)/T + (F(1,J) if J < m else F(0))
    price = scale + m*b
    lottery = [(v/T+b)/price for v in measures]
    assert (price,lottery) == rt.trial(rt.tally(votes,d),scale,T)
    rt.verify(votes,price,lottery)
    return price,lottery


def exact_names(votes,d):
    # The paper fixes names, recording their positions. Fill absent
    # cells by zero and transpose only after normalizing the law.
    m = len(votes[0])
    return {(I,u): F(sum(all(row[j] == i for i,j in zip(I,u)) for row in votes),len(votes))
            for I in combinations(range(m),d) for u in permutations(range(m),d)}


def parity(row):
    return sum(a>b for i,a in enumerate(row) for b in row[i+1:])%2


def reject(condition,reason):
    if condition:
        raise ValueError("corruption accepted: "+reason)
    print("rejected",reason)


def check():
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    for m in range(1,129):
        for d in range(1,m+1):
            assert schedule(m,d) == rt.parameters(m,d)
    print("8256 legal schedules")
    votes = [(0,1,2),(0,2,1),(2,0,1)]
    y = [F(1,3)]*3
    values = direct(votes,1,y)
    rounded = [F(ceil(3*v),3) for v in values]
    assert values == [F(5,9),F(7,27),F(11,27)] and rounded == [F(2,3),F(1,3),F(2,3)]
    assert [(1+x/3)*9 for x in rounded] == [11,10,11]
    print("first unrounded",*values,"rounded",*rounded)
    before = [[F(ceil(3*x),3) for x in row_charge(row,1,y)] for row in votes]
    reject([sum(col)/3 for col in zip(*before)] == rounded,"rounding before the mean")
    for m,d in [(3,1),(4,2),(5,3)]:
        laws = [[v for v in permutations(range(m)) if parity(v)==i] for i in (0,1)]
        assert exact_names(laws[0],d) == exact_names(laws[1],d)
        assert exact_names(laws[0],d+1) != exact_names(laws[1],d+1)
        z = [F(i+1,2*m) for i in range(m)]
        assert direct(laws[0],d,z) == direct(laws[1],d,z)
        assert rt.lottery(rt.tally(laws[0],d),3) == rt.lottery(rt.tally(laws[1],d),3)
        print("parity laws agree at order",d,"and differ at",d+1)
    repeated = [(0,1,2,3),(1,0,2,3)]
    y = [F(1,4)]*4
    exact = direct(repeated,2,y)
    reject(exact == direct(repeated,1,y),"loss of the second coordinate")
    damaged = rt.tally(repeated,2)
    damaged[2][(1,3)] = []
    reject(rt.charges(damaged,y)==exact,"missing intervening positions")
    for m,d in [(4,4),(11,4),(12,5)]:
        rows = [tuple(range(m)),tuple(reversed(range(m)))]
        for y in ([F(int(i==0)) for i in range(m)], [F(1,2*m)]*m, [F(2)]*m):
            direct(rows,d,y)
    # A positive residual and a genuinely omitted position.
    m = 80
    r,J = schedule(m,1)
    assert J < m
    x = [F(0)]*m
    x[-1] = F(1)
    first = direct([tuple(range(m))],1,x)
    reject(first[J] >= F(1,J+1),"missing omission allowance")
    print("boundary profiles passed, first omitted rank",J+1)
    count = 0
    for rows,d,T in [([(0,)],1,1), (votes,1,27), (votes,2,27),
                     (repeated,2,64), (repeated,4,4),
                     ([(0,1,2,3,4),(2,3,4,0,1)],4,6)]:
        m = len(rows[0])
        all_trials = [trial(rows,d,l,T) for l in range(1,m+1)]
        answer = min(all_trials,key=lambda pair: pair[0])
        assert answer == rt.lottery(rt.tally(rows,d),T)
        if T == m**3:
            assert answer == rt.lottery(rt.tally(rows,d))
        count += m
    print(count,"exact trials including four full searches")
    single = [(0,1,2)]
    tied = [trial(single,1,l,2) for l in (1,2,3)]
    assert all(cost==3 for cost,P in tied)
    assert tied[0][1] == [F(94,279),F(185,558),F(185,558)]
    assert rt.lottery(rt.tally(single,1),2)==tied[0]
    reject(tied[0]==min(tied),"breaking price ties by probability list")
    print("three more trials tied at price 3, first mass selected")
    print("ballot checks passed")


if __name__ == "__main__":
    check()
