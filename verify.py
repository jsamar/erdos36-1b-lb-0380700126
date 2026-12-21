#!/usr/bin/env python3
"""Exact check for the lower bound for the Erdos minimum overlap constant.
Only Python's standard library is used. See main.tex for the deductions.
"""
import json
from fractions import Fraction as F
from math import factorial
from pathlib import Path

BASE=10**32                 # fixed-point scale for each trig iteration
ERR=F(1,10**18)             # uniform error granted to sine and cosine
MILLION=10**6
EPS=F(74,MILLION)
ETA0=F(4,MILLION)
ETA=F(2,MILLION)

def ceil(q):
    return -((-q.numerator)//q.denominator)

def lower_abs(a,b):
    if a*b<=0:return 0
    return min(abs(a),abs(b))

def require(test):
    if not test:
        raise ArithmeticError("certificate check failed")

def trig(t,n):
    """cos(j t/n), j=0,...,2n, and sin(t), with a proved error bound."""
    require(0<t and 1<=n<=10**6 and t/n<=F(1,20))
    u=t/n
    # Terms through degrees 18,19 for cos and sin, respectively.
    c=int(BASE*sum((-1)**j*u**(2*j)/factorial(2*j) for j in range(10)))
    s=int(BASE*sum((-1)**j*u**(2*j+1)/factorial(2*j+1) for j in range(10)))
    require(u**19/factorial(19)<F(1,BASE))
    # In complex norm the step error is <=4/BASE, floor rounding <=2/BASE.
    # For current error E <= 1 we have E_next <= E + 10/BASE.
    require(F(20*n,BASE)<=ERR)
    a,b=BASE,0
    cols=[a]
    for j in range(1,2*n+1):
        a,b=(a*c-b*s)//BASE,(a*s+b*c)//BASE
        cols.append(a)
        if j==n:sn=b
    return cols,sn

def evaluate(case,D,C,lo,hi):
    n,d=case['n'],case['d']
    require(d>=1 and n>=1 and n%d==0)
    a,c,h,b=[F(v,D) for v in case['abcd']]
    require(c<=0 and -1<=lo<=hi<=1)
    left=min(a+c*(F(2,3)+m*m/2)+b*m for m in (lo,hi))
    # Common denominator. All trigonometric samples have denominator BASE.
    Hden=60*D**3*BASE*n*n
    def fixed(q):
        t=q*Hden
        require(t.denominator==1)
        return int(t)
    c0=fixed(2*a);c2=fixed(2*c/(n*n))
    X=[c0+c2*j*j for j in range(2*n+1)]
    Z=[fixed(4*b)]*(n+1)
    W=[fixed(h)]*(n+1)
    xerr=zerr=werr=F(0)
    x2=4*abs(c); z2=w2=F(0)

    tables={}
    def cosine(t,cx,cz,cw):
        nonlocal xerr,zerr,werr,x2,z2,w2
        co,sn=trig(t,n)
        if 'B' in case:tables[t]=co
        fx=fixed(cx/BASE);fz=fixed(cz/BASE);fw=fixed(cw/BASE)
        if fx:
            for j,q in enumerate(co):
                X[j]+=fx*q
        if fz:
            for j in range(n+1):
                Z[j]+=fz*co[n-j]
        if fw:
            for j in range(n+1):
                W[j]+=fw*co[n-j]
        xerr+=abs(cx)*ERR; zerr+=abs(cz)*ERR; werr+=abs(cw)*ERR
        x2+=abs(cx)*t*t; z2+=abs(cz)*t*t; w2+=abs(cw)*t*t
        return F(abs(sn),BASE)

    for row in case['waves']:
        t,w,u,v=(F(q,D) for q in row)
        require(w>=0)
        s=cosine(t,-2*w,-4*w*v*t,-4*w*u)
        left-=w*((s+ERR)**2/t**2+v*v+u*u)
    for row in case['chords']:
        t,l,r,R,p,lw,rw=(F(q,D) for q in row)
        require(l<=r and min(R,p,lw,rw)>=0)
        s=cosine(t,2*p,F(0),2*(p*(l+r)+lw-rw))
        left+=p*(max(0,s-ERR)**2/t**2+l*r-R**2)+lw*l-rw*r
    for row in case['goals']:
        t,R,w=(F(q,D) for q in row)
        require(w>=0)
        cosine(t,F(0),2*w*t,F(0))
        left+=w*R

    # The subadditivity corrections are constant on each open grid cell.
    steps=[0]*(2*n+1)
    for k,j,wi in case['sub']:
        require(wi>=0 and k>=2 and j>=0 and k*(j+1)<=2*d)
        scale=n//d
        for l,r,q in [(j,j+1,F(2*k*wi,D)),(j*k,(j+1)*k,F(-2*wi,k*D))]:
            steps[l*scale]+=fixed(q)
            steps[r*scale]-=fixed(q)
    offsets=[]
    val=0
    for j in range(2*n):
        val+=steps[j]
        offsets.append(val)
    # Piecewise trapezoid estimate, using both one-sided limits at jumps.
    # H(X,Y,Z) = (X+Y+max(|X|+|Y|,|Z|))/2 is convex.
    ih=iw=0
    for j in range(n):
        for k in (j,j+1):
            x=X[k]+offsets[j]
            y=X[2*n-k]+offsets[2*n-1-j]
            ih+=x+y+max(abs(x)+abs(y),abs(Z[k]))
            iw+=abs(W[k])
    denom=F(ih,4*n*Hden)+2*xerr+zerr+(2*x2+z2)/(12*n*n)
    upperW=F(iw,4*n*Hden)+werr/2+w2/(24*n*n)
    require(denom>0)
    # Bounds for G(x) = |X(x)| + |X(2-x)| on each open cell.
    g=[]
    dx=ceil((xerr+x2/(8*n*n))*Hden)
    for j in range(n):
        k=2*n-1-j
        def lower(i):
            return max(0,lower_abs(X[i]+offsets[i],X[i+1]+offsets[i])-dx)
        g.append(lower(j)+lower(k))
    return left-upperW,denom,g,Hden,tables

def check_cauchy(row,D,g,g0,den,co):
    n=row['n']
    require(len(g0)==n)
    B=row['B']
    waves=row['waves']
    # Adjoin the first moment, with coefficient rounded upwards.
    mass=(-row['abcd'][1]+1)//2
    atoms_to_pay=row['chords']+[[0,0,0,0,mass,0,0]]
    require(len(B)==len(atoms_to_pay))
    require(all(len(b)==len(waves) for b in B))
    require(all(w>0 and v==0 for _,w,_,v in waves))
    total=F(0)
    sq=[0]*n
    # In R each trigonometric term is scaled by BASE*D^2.
    for chord,b in zip(atoms_to_pay,B):
        t,_,_,R,rho,_,_=chord
        require(R==0)
        if rho==0:continue
        total+=sum(F(rho*q*q,w*D*D) for q,(_,w,_,_) in zip(b,waves))
        atoms=([(t,2*t*D)] if t else [])+[(f,-2*f*q) for q,(f,_,_,_) in zip(b,waves) if q]
        values=[0 if t else 4*BASE*D**2]*(n+1)
        error=0
        for f,coeff in atoms:
            table=co[F(f,D)]
            # Index i here denotes the argument 1-x.
            for i in range(n+1):
                values[i]+=coeff*table[i]
            error+=abs(coeff)*(ERR+F(f*f,8*n*n*D*D))
        extra=ceil(BASE*error)
        for i in range(n):
            bound=max(abs(values[i]),abs(values[i+1]))+extra
            sq[n-1-i]+=rho*bound*bound
    require(total<1)
    safety=F(int((1-total)*10**25),10**25)
    threshold=safety*D*(BASE*D**2)**2/(EPS*den**2)
    num=threshold.numerator;div=threshold.denominator
    # Check the residual estimate pointwise, without dividing by G.
    e0=int(den*ETA0);e=int(den*ETA)
    for i in range(n):
        require(div*sq[i]<=num*(g0[i]+e0)*(g[i]+e))
    return total

def fixed_conditions(data):
    """Check the coverage of all branches using only the rational metadata."""
    import itertools
    D=data['scale']; cases=data['cases']
    m=F('0.0045')
    t0=F('3.14')
    small=F('0.384');big=F('0.395')
    limit=F('0.0063')
    specs={'odd1':(m,F(1,20)), 'odd2':(F(1,20),F(1))}
    for name in specs:
        require(not cases[name]['chords'] and not cases[name]['goals'])
    row,=cases['V3']['goals']
    freq,bound,w=(F(q,D) for q in row)
    require(freq==t0 and 0<=bound<=limit and w>=0)
    require(not cases['V3']['chords'])
    specs['V3']=(-m,m)
    for name,l0,r0 in [('low',0,small),('high',big,1),('pre',small,big)]:
        require(not cases[name]['goals'])
        for row in cases[name]['chords']:
            t,l,r,R=(F(q,D) for q in row[:4])
            require(t==t0 and l<=l0 and r>=r0 and R>=limit)
        specs[name]=(-m,m)
    pre=cases['pre']
    require(pre['abcd'][3]==0 and all(v==0 for _,_,_,v in pre['waves']))
    # Frequencies of the real Fourier coefficients in the central region.
    domains={t0:(small,big),F(25):(-1,1),F(30):(-1,1),F('27.5'):(-1,1),F(23):(-1,1),F('35.75'):(-1,1)}
    cuts={t:set(interval) for t,interval in domains.items()}
    boxes=[]
    for name,case in cases.items():
        if name in specs:continue
        require(name.startswith('guard') and not case['goals'])
        require(case['abcd'][3]==0 and case['n']==pre['n'])
        specs[name]=(F(0),F(0))
        box=dict(domains)
        for row in case['chords']:
            t,l,r,R=(F(q,D) for q in row[:4])
            require(t in domains and R==0)
            left,right=box[t]
            box[t]=(max(l,left),min(r,right))
            require(box[t][0]<=box[t][1])
            cuts[t].update(box[t])
        boxes.append(box)
    axes=[list(itertools.pairwise(sorted(cuts[t]))) for t in domains]
    for cell in itertools.product(*axes):
        require(any(all(box[t][0]<=l and r<=box[t][1] for t,(l,r) in zip(domains,cell)) for box in boxes))
    require(set(specs)==set(cases))
    return specs

def dec(v):
    q=(v.numerator*10**12)//v.denominator
    return f'{q//10**12}.{q%10**12:012d}'

def main():
    data=json.loads(Path(__file__).with_name('certificate.json').read_text())
    def integers_only(v):
        if type(v) is int:return True
        if type(v) is list:return all(integers_only(i) for i in v)
        if type(v) is dict:return all(integers_only(i) for i in v.values())
        return False
    require(integers_only(data))
    D=data['scale']
    require(D>0)
    C=F(data['target'],10**9)
    require(F('0.380681')<=C<1)
    specs=fixed_conditions(data)
    print(f'Rational coverage checked. {len(specs)} inequalities to verify.')
    minimum=None
    for name,(lo,hi) in specs.items():
        row=data['cases'][name]
        numerator,denominator,g,den,co=evaluate(row,D,C,lo,hi)
        if name=='pre':
            gap=C*(denominator+ETA0/2)-numerator
            require(gap<EPS)
            print('Budget margin >=',dec(EPS-gap))
            g0=g
            print(f"{name:16s} weighted budget <= {EPS}")
            continue
        if name.startswith('guard'):
            check_cauchy(row,D,g,g0,den,co)
            denominator+=ETA/2
        value=numerator/denominator
        print(f'{name:16s} ratio >= {dec(value)}')
        require(value>C)
        minimum=min(minimum,value) if minimum is not None else value
    print(f'Minimum certificate ratio >= {dec(minimum)}')
    print(f'Verified a uniform lower bound strictly above {C}.')
if __name__=='__main__':main()
