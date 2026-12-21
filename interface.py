"""Match the Lean evaluation to rational backward iteration and continuants."""
import sys
from fractions import Fraction as F
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent / "examples"))
from transition import value, backward, fraction

def validate(rows):
    values = {}
    for line in rows:
        _,k,r,a,b = line.split()
        k,r,a,b = map(int,(k,r,a,b))
        if k in values or b <= 0 or k not in {1,2,3,4,5,6,8} or r != k*k//4:
            raise ValueError("wrong or duplicated table index")
        c, L = F(k,4), F(2,k*k)
        if 2*(1+r)*L < 1 or F(a,b) != value(c):
            raise ValueError("cutoff or value differs")
        values[k] = F(a,b)
    if len(values)!=7:
        raise ValueError("incomplete table")

def verify(path):
    if not __debug__: raise RuntimeError("assertions disabled")
    lines=Path(path).read_text().splitlines()
    rows=[s for s in lines if s.startswith("table ")]
    validate(rows)
    for bad in [rows[:-1], rows+[rows[-1]], ["table 1 0 1 1"]+rows[1:], ["table 1 2 2 1"]+rows[1:]]:
        try: validate(bad)
        except ValueError: continue
        raise RuntimeError("corrupted table accepted")
    assert [s for s in lines if s.startswith("narrow ")]==[
        "narrow 1200 (1/10^57) = true","narrow 20 (1/10^57) = false","narrow 1200 0 = false"]
    for n, w, expected in [(1200,F(1,10**57),True),(20,F(1,10**57),False),(1200,0,False)]:
        lo,hi = backward(n,F(0)),backward(n,F(1,2*n))
        assert lo==fraction(n,F(0)) and hi==fraction(n,F(1,2*n))
        assert 0<=hi-lo and (hi-lo<w)==expected
    print("Agreed on seven exact values and three width decisions. Rejected four corrupted tables.")
if __name__=="__main__":
    verify(sys.argv[1])
