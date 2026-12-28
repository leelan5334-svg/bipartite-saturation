"""Compare the boundary classification with direct forbidden-copy checks (n <= 4)."""
from itertools import product
from collections import Counter
from math import comb

def run(m,n,s):
    row=(1<<n)-1
    opt=[-1,-1];counts=[0,0]
    def full(D):
        return sum(r==0 for r in D),sum(all(r>>j&1==0 for r in D) for j in range(n))
    for D in product(range(1<<n),repeat=m):
        b=sum(d.bit_count() for d in D)
        if b<min(opt):continue
        p,q=full(D)
        if p<s-1 and (m<n or q<s-1):continue
        ok=True
        for i,x in enumerate(D):
            for j in range(n):
                if x>>j&1:
                    pp,qq=full(D[:i]+(x^(1<<j),)+D[i+1:])
                    if not ((pp>p and pp>=s) or (m==n and qq>q and qq>=s)):
                        ok=False;break
            if not ok:break
        if not ok:continue
        for which in range(2):
            if which==0 and (p>=s or (m==n and q>=s)):continue
            if b>opt[which]:
                counts[which]=0;opt[which]=b
            if b==opt[which]:counts[which]+=1
    r=m-s+1
    if m<n:
        expected=(comb(m,r)*n**r,)*2;gain=r
    elif r==1:
        expected=(n*n,)*2;gain=1
    elif r==2:
        ordinary=comb(n,2)**2*2
        expected=(ordinary,ordinary+2*n*comb(n,2));gain=2
    else:
        expected=(comb(n,r)**2*r*r,)*2;gain=2*r-2
    if tuple(counts)!=expected or opt!=[gain,gain]:raise ValueError((m,n,s,opt,counts,expected))
    print(m,n,s,m*n-gain,*counts)
if __name__=='__main__':
    print('m n s min_edges ordinary_labelled strong_labelled')
    for n in range(1,5):
        for m in range(1,n+1):
            for s in range(1,m+1):run(m,n,s)
    print('PASS all 20 parameter triples.')
