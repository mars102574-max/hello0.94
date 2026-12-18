"""Proposals for the full first-order interval checker.

Polynomial coefficients are read from the executable Lean source. An
incorrect proposal cannot enter a proof. Each endpoint is evaluated
again by the Lean kernel in RS.Window, with no external root data.
"""
from decimal import Decimal
from pathlib import Path
import math,re

S,D,K=2**96,10**24,10**18
C=628318530717958647692
Q=2**48
B=2**60
BASE=S**5*D*K
UNIT=S**4*D*K
NUM=67547455761558514
text=(Path(__file__).resolve().parent/"src/Psi094/RS/Digits.lean").read_text()
def coefficients(i):
    literal=text.split(f'def c{i} : List ℤ := [',1)[1].split(']',1)[0]
    return tuple(reversed([int(t) for t in literal.split(',')]))
C0,C3=coefficients(0),coefficients(3)
assert len(C0)==28 and len(C3)==25
F3=tuple(q/D for q in C3)

def linear(p):
    z=1-abs(4*p-2)
    a=0.
    for c in F3:a=c+z*a
    return (-NUM/K if 2*p<=1 else NUM/K)*a

def evaluate(c,z):
    a=0
    for k in c:a=k+((a*z)>>96)
    return a

def interval(nu,n,d,*,sharp=False):
    m=max(0,math.isqrt(n*10**20*S*S//(d*C))-nu*S)
    u=min(m,S)
    z=4*u-S if 2*u<=S else 3*S-4*u
    a=evaluate(C0,z)
    b=evaluate(C3,z)*(1 if 2*u<=S else -1)
    r=math.isqrt(S**3//(nu*S+m))
    patch=(r*a*K*S**2-r**3*NUM*b)*S**2
    top=r+2**49
    if sharp and nu<100:raise ValueError('The sharper RS bound requires nu >= 100')
    cost=(84*10**40 if sharp else 63*10**41)*top**5+4*10**29*S**5
    return patch if nu%2==0 else -patch,cost

def propose(wa,p,sample,*,sharp=False):
    from fast_math import dec_cos_sin,TWO_PI
    nu,d=wa["ν"],wa["den"]
    k=p-wa["pLoWin"]
    if not 0<=k<=wa["pHiWin"]-wa["pLoWin"]:
        raise ValueError("endpoint outside the anchor")
    f=(wa['phi0T96']+wa['phi1T96']*k//d+((wa['phi2T128']*k*k)>>32)//(d*d))%(1<<96)
    re,im=dec_cos_sin(TWO_PI*Decimal(f)/S)
    x,y=sample[0]-B,sample[1]-B
    a=2*(round(re*Q)*x-round(im*Q)*y)
    eps=(wa["epsGrid48"]*7>>2)+14000
    # Extra guard for the proposal's rounded trig values.
    slack=2*((wa["phiErr48"]+280)*(abs(x)+abs(y))+eps*Q)
    patch,cost=interval(nu,p,d,sharp=sharp)
    value=a*UNIT-patch
    width=slack*UNIT+cost
    return (width*Q+BASE-1)//BASE+4,Decimal(value)/BASE
