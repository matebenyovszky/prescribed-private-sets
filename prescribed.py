"""Construct actual systems for Prescribed.md. Standard library only."""
from math import gcd,lcm
from itertools import combinations
from functools import cache
from math import isqrt
def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))


def nextprime(k):
    while not prime(k+1):
        k += 1
    return k+1


def vp(x, p):
    j = 0
    while x % p == 0:
        j += 1
        x //= p
    return j


def part(x, u):
    y = 1
    while (d := gcd(x, u)) > 1:
        y *= d
        x //= d
    return y


class Digits:
    def __init__(self):
        self.rows = []
        self.N = 1
        self.finished = False
        self.cost = 0

    def step(self, p, ordinary, final=None):
        assert not self.finished and prime(p) and len(ordinary) == p-1
        labels = list(ordinary)
        if final is not None:
            labels.append(final)
            self.finished = True
        assert len(set(labels)) == len(labels)
        v = p**vp(self.N, p)
        if self.finished:
            assert lcm(*labels)*v == self.N
        for t, d in enumerate(labels, 1):
            assert d > 0 and self.N % d == 0 and gcd(p, d) == 1
            mod = p*v*d
            a = (t*v*pow(d, -1, p*v) % (p*v))*d
            assert a % d == 0 and a % (p*v) == t % p*v
            assert self.N % mod and (p*self.N) % mod == 0
            self.rows.append((a, mod))
        self.N *= p
        self.cost += p-1

if not __debug__:
    raise RuntimeError("Enable assertions")

def F(n):
    ans,p=0,2
    while p*p<=n:
        while n%p==0:
            n//=p
            ans+=p-1
        p+=1
    return ans+n-1

def build(u,w,Y,s=0):
    assert u>=2 and w>=1 and Y and Y<=set(range(w)) and s>=0
    ell=nextprime(max(u,w,2))
    R=nextprime(ell)
    M=lcm(*range(1,R))**(w+u)*2**s
    x=Digits()
    for p in range(2,R):
        if prime(p):
            for _ in range(vp(M,p)): x.step(p,range(1,p))
    assert x.N==M and len(x.rows)==F(M)
    e=M*R
    lines=[(0,e)]+[(M*i%(R*i),R*i) for i in range(2,R)]
    columns=[]
    order=sorted(range(w),key=lambda y:y not in Y)
    for lam,y in enumerate(order,1):
        c=R*y
        if y in Y:c+=w*pow(w,-1,R)
        d=w*M//ell**lam*(R if y in Y else 1)
        columns.append((M*c%d,d))
    rows=x.rows+lines+columns
    H=[ell**j for j in range(u-1)]+[e//part(e,u)]
    return rows,e,H,M,R

def inspect(rows,e,u,H,w,Y):
    D=part(e,u)
    E=e//D
    assert len(set(H))==len(H)==u and H[0]==1 and H[-1]==E and all(E%j==0 for j in H)
    assert (0,e) in rows
    old=[(a,d) for a,d in rows if d!=e]
    mods=[d for a,d in rows]
    assert len(set(mods))==len(rows) and lcm(*mods)==e*w and min(mods)>1
    assert all(0<=a<d for a,d in rows)
    # Check the private set on the whole distinguished congruence.
    priv={y for y in range(w) if not any((e*y-a)%d==0 for a,d in old)}
    assert priv==Y
    update=[(e*j%(u*D*t),u*D*t) for j,t in enumerate(H)]
    assert not set(mods).intersection(d for a,d in update)
    assert lcm(*(d for a,d in old+update))==e*w//gcd(w,u)*u
    g=gcd(u,w)
    counts=[0]*u
    for y in Y:
        for i in range(u):
            hits=[j for j,(a,d) in enumerate(update) if (e*(y+i*w)-a)%d==0]
            assert hits==[(y+i*w)%u]
            counts[hits[0]]+=1
    assert counts==[g*sum(y%g==j%g for y in Y) for j in range(u)]
    return sum(bool(c) for c in counts)

@cache
def masks(d):
    return [sum(1<<j for j in range(i,120,d)) for i in range(d)]

def feasible(L):
    # Direct cover search on period 120. No orbit or digit pruning.
    def visit(i,holes):
        if not holes:return True
        if sum(max((holes&m).bit_count() for m in masks(d)) for d in L[i:])<holes.bit_count():return False
        return any(visit(i+1,holes&~m) for m in masks(L[i]))
    return visit(0,(1<<120)-1)

def small():
    rows=[(1,2),(1,3),(2,6),(0,30),(2,5),(8,10),(9,15),
          (96%40,40),(6,120),(4,8),(18,24)]
    # Coefficients c for restricted columns are 16,1 (mod 20),
    # and c for unrestricted columns are 2,3 (mod 4).
    D=sorted(d for a,d in rows)
    assert inspect(rows,30,2,[1,15],4,{0,1})==2
    def scan(L):
        priv=set()
        for t in range(120):
            hits=[d for a,d in L if (t-a)%d==0]
            assert hits
            if len(hits)==1:priv.add(hits[0])
        return priv
    assert scan(rows)==set(D)
    for b in (0,1):
        after=[(a,d) for a,d in rows if d!=30]+[(30*b%4,4),(30*(1-b),60)]
        assert {4,60}<=scan(after)
    assert feasible(D)
    assert all(not feasible(s) for s in combinations(D,10))
    alt=rows.copy()
    alt[8:10]=[(36,120),(6,8)]
    assert sorted(d for a,d in alt)==D and scan(alt)==set(D)
    assert inspect(alt,30,2,[1,15],4,{0,2})==1
    for b in (0,1):
        after=[(a,d) for a,d in alt if d!=30]+[(30*b%4,4),(30*(1-b),60)]
        assert scan(after)&{4,60}==({4} if b==0 else {60})
    print("Period 120: all 11 deletions impossible, same moduli give J=1 and J=2 in both orientations.")

def main():
    small()
    count=joint=noncop=0
    for u in range(2,9):
        for w in range(1,9):
            g=gcd(u,w)
            got=set()
            fixed={}
            for mask in range(1,2**w):
                Y={j for j in range(w) if mask>>j&1}
                rows,e,H,M,R=build(u,w,Y,(u+w)%3)
                signature=(sorted(d for a,d in rows),H)
                assert fixed.setdefault(len(Y),signature)==signature
                assert len(rows)==F(e*w)+w-F(w)
                # Full enumeration of the remaining R by w grid.
                tail=rows[F(M):]
                assert all(any((M*c-a)%d==0 for a,d in tail) for c in range(R*w))
                J=inspect(rows,e,u,H,w,Y)
                got.add((len(Y),J))
                count+=1
                noncop+=gcd(g,w//g)>1
            expected={(z,t*(u//g)) for z in range(1,w+1)
                      for t in range(1,g+1) if t<=z<=t*(w//g)}
            assert got==expected
            joint+=len(got)
    print("Prescribed sets",count,"of which gcd(g,h)>1",noncop)
    print("Distinct (u,w,z,J) verified",joint)
    print("PASS")
if __name__=="__main__":main()
