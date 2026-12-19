#!/usr/bin/env python3
"""Independent 36a changed-layer verifier (exact Bernstein + Arb 1D Taylor)."""
from fractions import Fraction as F
from math import comb,factorial
import json,sys
from pathlib import Path
from flint import arb,ctx
ctx.prec=192

def need(ok,label):
    if not ok: raise ValueError(label)

def add(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c
def scale(a,k): return [x*k for x in a]
def compose_linear(poly,a,b):
    n=len(poly)-1
    return [b**k*sum(poly[j]*comb(j,k)*a**(j-k) for j in range(k,n+1)) for k in range(n+1)]

def laguerre(c, fourier=False):
    # L_k^1(x)=sum_j (-x)^j binom(k+1,j+1)/j!
    return [sum(c[k]*F((-1)**(j+k*fourier)*comb(k+1,j+1),factorial(j)*(k+1))
         for k in range(j,len(c))) for j in range(len(c))]

def positive_ray(poly,lower):
    hi=F(512)
    need(hi>lower and all(c>0 for c in compose_linear(poly,hi,F(1))), 'positive shift fails')
    coeff=compose_linear(poly,lower,hi-lower)
    n=len(coeff)-1
    be=[sum(coeff[k]*F(comb(j,k),comb(n,k)) for k in range(j+1)) for j in range(n+1)]
    checks=0; q=[(be,0)]
    while q:
        col,depth=q.pop()
        checks+=1
        if min(col)>0: continue
        need(depth<35 and min(col[0],col[-1])>0,'Bernstein interval fails')
        left=[col[0]]; right=[col[-1]]
        for i in range(n):
            col=[(x+y)/2 for x,y in zip(col,col[1:])]
            left.append(col[0]);right.append(col[-1])
        q.extend(((left,depth+1),(right[::-1],depth+1)))
    return checks

def toarb(x): return arb(F(x).numerator)/arb(F(x).denominator)
def horner(c,x):
    y=arb(0)
    for a in reversed(c): y=y*x+a
    return y
def diff(c): return [i*c[i] for i in range(1,len(c))]
def below_pair(d,P,r,R):
    bs=[[[F(x) for x in row] for row in blk] for blk in d['A_blocks']]
    beta=F(d['beta'])
    need(beta==F(1,4),'this verifier specializes beta=1/4')
    b=bs[0][0][1:]; bs[0]=[row[1:] for row in bs[0][1:]]
    T=[[F(1)],[F(0),F(1)]]
    for k in range(2,max(len(A) for A in bs)):
        T.append(add(mul([0,2],T[-1]),scale(T[-2],-1)))
    # t=(2u-r-R)/(R-r). For u=v, w=0, every harmonic angular factor equals 1.
    midpoint=(r+R)/2; halfspan=(R-r)/2
    Z=[F(0)]
    for A in bs:
        for i,row in enumerate(A):
            for j,w in enumerate(row):Z=add(Z,scale(mul(T[i],T[j]),w))
    B=[F(0)]
    for i,x in enumerate(b): B=add(B,scale(T[i],2*x))
    W=[toarb(x)*(-toarb(r)/2).exp() for x in compose_linear(P,midpoint,halfspan)]
    W=add(W,[toarb(x) for x in Z])
    B=[toarb(x) for x in B]
    g=toarb(beta*halfspan)
    gd=diff(B)
    gdd=diff(gd)
    W1=diff(W); W2=diff(W1)
    def evalfun(t): return horner(W,t)+(g*(t+1)).exp()*horner(B,t)
    def eval1(t): return horner(W1,t)+(g*(t+1)).exp()*(horner(gd,t)+g*horner(B,t))
    def eval2(t): return horner(W2,t)+(g*(t+1)).exp()*(horner(gdd,t)+2*g*horner(gd,t)+g*g*horner(B,t))
    q=[(F(-1),F(1),0)]; n=0
    while q:
        x,y,dep=q.pop()
        n+=1
        m=(x+y)/2; h=(y-x)/2
        tm,th=toarb(m),toarb(h)
        a=evalfun(tm); ap=abs(eval1(tm)); dd=eval2(arb(tm,th))
        ub=a+ap*th+arb.max(arb(0),dd)*th*th/2
        if ub<0: continue
        need(a.upper()<0 and dep<30,'nonnegative pair value or unresolved')
        q.extend(((x,m,dep+1),(m,y,dep+1)))
    return n

def main():
    loc=Path(__file__).resolve().parent
    d=json.loads((Path(sys.argv[1]) if len(sys.argv)>1 else loc/'cert_36a.json').read_text())
    c=list(map(F,d['c_laguerre'])); r,R=F(d['rho0']),F(d['rho1'])
    p=laguerre(c);q=laguerre(c,True)
    np=positive_ray(scale(p,-1),R)
    nq=positive_ray(q,F(0))
    ni=below_pair(d,p,r,R)
    print(f'Independent exact Bernstein checks: tail {np} cells, Fourier {nq} cells; independent Arb pair: {ni} cells.')
if __name__=='__main__':main()
