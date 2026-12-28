"""Check both saturation conventions directly by enumerating complete rectangles.
Only the standard library is used. Contractions and interpolation are not used here.
"""
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from math import comb
import argparse


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def amount(m,n,s,t):
    if m>n:
        return amount(n,m,s,t)
    p,r=s-1,t-1
    if m<p or n<r:
        return m*n
    if m<r:
        return m*n-(m-p)*(n-r)
    d=min(m-p,max(r-p,(m+n-p-r)//2))
    return m*n-d*(m+n-p-r-d)


def closed(m,n,s,t):
    """Independent case-free expression in the separate finite-edge-set question."""
    m,n=sorted((m,n))
    gap=max(0,(t-s)-(n-m))
    k=min(max(0,m-t+1),gap//2)
    return m*n-max(0,m-s+1)*max(0,n-t+1)-k*(gap-k)


def construction(m,n,s,t):
    require(1<=s<=t and 1<=m<=n,"Use positive ordered parameters")
    p,r=s-1,t-1
    if m<p or n<r:
        return [(1<<n)-1]*m
    if m<r:
        return [(1<<n)-1]*p+[(1<<r)-1]*(m-p)
    d=min(m-p,max(r-p,(m+n-p-r)//2))
    return ([(1<<n)-1]*p + [(1<<(n-d))-1]*(m-p-d) +
            [((1<<p)-1)+sum(1<<(n-d+(i+j)%d) for j in range(r-p)) for i in range(d)])


def masks(m,n):
    return {(s,t):list({sum(1<<(i*n+j) for i in A for j in B)
                       for a,b in {(s,t),(t,s)}
                       for A in combinations(range(m),a) for B in combinations(range(n),b)})
            for t in range(1,n+2) for s in range(1,t+1)}


def classification(G,all_edges,rects):
    missing=G^all_edges
    if not missing:
        return True,not rects
    covered=0
    clean=True
    for R in rects:
        lost=R&missing
        if not lost:
            clean=False
        elif not (lost & (lost-1)):
            covered|=lost
    return covered==missing,clean and covered==missing


def census(m,n):
    samples=masks(m,n)
    all_edges=(1<<(m*n))-1
    best={key:[m*n+1,m*n+1] for key in samples}
    for (s,t),rects in samples.items():
        H=construction(m,n,s,t)
        G=sum(row<<(n*i) for i,row in enumerate(H))
        value=amount(m,n,s,t)
        require(closed(m,n,s,t)==value and G.bit_count()==value and classification(G,all_edges,rects)==(True,True),
                ("construction",m,n,s,t,H,value))
        # At this point a matching upper bound has been checked for both conventions.
        best[s,t]=[value,value]
    tested=0
    for rows in combinations_with_replacement(range(1<<n),m):
        tested+=1
        G=sum(row<<(n*i) for i,row in enumerate(rows))
        size=G.bit_count()
        for key,rects in samples.items():
            if not rects or size>=best[key][1]:
                continue
            strong,ordinary=classification(G,all_edges,rects)
            if strong:
                best[key][0]=min(size,best[key][0])
            if ordinary:
                best[key][1]=min(size,best[key][1])
    require(tested==comb(2**n+m-1,m),"Missing row orbit")
    for (s,t),two in best.items():
        expected=amount(m,n,s,t)
        require(two==[expected,expected],("different minimum",m,n,s,t,expected,two))
    return tested,len(best),[best[2,t][0] for t in range(2,n+2)]


def audit():
    text=[]
    def say(t):
        print(t,flush=True)
        text.append(t)
    say("Direct rectangle tests. Rows sorted to remove permutations, columns kept labelled.")
    total=0
    numbers=0
    for n in range(1,6):
        for m in range(1,n+1):
            count,params,ex=census(m,n)
            total+=count
            numbers+=params
            say(f"{m} by {n}: {count} row orbits, {params} parameter pairs. K(2,t) minima for t=2..{n+1}: {ex}.")
    say(f"PASS. {total} row orbits, {numbers} quadruples (m,n,s,t), {2*numbers} minima.")
    # Compare the integer optimization and the actual template in a larger range.
    count=0
    for m in range(1,27):
        for n in range(m,35):
            for t in range(1,n+2):
                for s in range(1,min(t,m+1)+1):
                    p,r=s-1,t-1
                    value=amount(m,n,s,t)
                    require(value==closed(n,m,s,t),("closed form",m,n,s,t))
                    H=construction(m,n,s,t)
                    require(len(H)==m and all(0<=row<2**n for row in H) and
                            sum(row.bit_count() for row in H)==value,("count",m,n,s,t))
                    if m>=r:
                        options=[m*n-d*(m+n-p-r-d) for d in range(r-p,m-p+1)]
                        require(value==min(options),("integer optimum",m,n,s,t))
                    if m==n and n>=r+(r-p)//2:
                        require(value==(p+r)*n-(p+r)**2//4,("eventual formula",m,n,s,t))
                    count+=1
    say(f"Checked edge counts and scalar optimization in {count} further parameter cases.")
    z=0
    for m in range(0,19):
        for n in range(0,19):
            for s in range(1,22):
                for t in range(s,22):
                    require(amount(m,n,s,t)==closed(m,n,s,t),("boundary",m,n,s,t))
                    z+=1
    say(f"Cross-checked the two formulas on {z} cases including empty hosts and forbidden graphs larger than the host.")
    say("PASS. This is a finite check, separate from the proof of the symbolic inequalities.")
    return "\n".join(text)+"\n"


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--record",action="store_true")
    args=parser.parse_args()
    data=audit()
    log=Path(__file__).resolve().parents[1]/"verification/general-check.txt"
    if args.record:
        log.write_text(data,encoding="utf-8")
    elif log.exists():
        require(log.read_text(encoding="utf-8")==data,"Changed finite results")
