"""Small direct checks of the norm columns, including every 4-set in 27 columns."""
from itertools import combinations, product
from collections import Counter


def rank(columns,p):
    rows=[list(x) for x in columns]
    i=0
    for j in range(len(rows[0])):
        if i==len(rows):
            break
        pivot=next((k for k in range(i,len(rows)) if rows[k][j]),None)
        if pivot is None:
            continue
        rows[i],rows[pivot]=rows[pivot],rows[i]
        rows[i]=[(a*pow(rows[i][j],-1,p))%p for a in rows[i]]
        for k in range(i+1,len(rows)):
            if rows[k][j]:
                t=rows[k][j]
                rows[k]=[(a-t*b)%p for a,b in zip(rows[k],rows[i])]
        i+=1
    return i


def check(columns,order,p):
    dependent=0
    count=0
    for group in combinations(columns,order):
        count+=1
        if rank([x[:-1] for x in group],p)<order:
            dependent+=1
        assert rank(group,p)==order
    assert dependent>0
    print(len(columns),"columns, order",order,"subsets",count,
          "dependencies removed by norm",dependent)


def triples():
    # In F_3[t]/(t^2+1), norm(x+ty) = x^2+y^2.
    cols=[(1,x,y,(x*x+y*y)%3) for x,y in product(range(3),repeat=2)]
    check(cols,3,3)
    rows=[[sum(a*b for a,b in zip(r,c))%3 for c in cols]
          for r in product(range(3),repeat=4)]
    for i,j,k in combinations(range(len(cols)),3):
        hist=Counter((r[i],r[j],r[k]) for r in rows)
        assert len(hist)==27 and set(hist.values())=={3}


def mul(u,v):
    # F_5[t]/(t^3+t+1), an irreducible cubic since it has no root.
    z=[0]*5
    for i,x in enumerate(u):
        for j,y in enumerate(v):
            z[i+j]+=x*y
    for i in (4,3):
        z[i-3]-=z[i]
        z[i-2]-=z[i]
    return tuple(x%5 for x in z[:3])


def quadruples():
    cols=[]
    for u in list(product(range(5),repeat=3))[:27]:
        z=(1,0,0)
        for _ in range(31):  # 1+5+25
            z=mul(z,u)
        assert z[1:]==(0,0) and bool(z[0])==any(u)
        cols.append((1,)+u+mul(u,u)+(z[0],))
    check(cols,4,5)


if __name__=="__main__":
    triples()
    quadruples()
