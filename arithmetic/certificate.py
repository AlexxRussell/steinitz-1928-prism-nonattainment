from itertools import combinations,product
from math import comb,lcm,gcd
from hashlib import sha256
from fractions import Fraction as F
from flint import fmpq as R, fmpq_mpoly_ctx
import numpy as np
def require(test, label):
    if not test:
        raise AssertionError(label)

# Input
normals=[(393,0,8576,8585),(18602,12039,2358,22283),
         (-917,8484,-1572,8677),(-10349,5122,3406,12039)]
pairs=[(20059,10000,1,1),(7,3,19,20)]
boxes=[(-22,-10,0,2,1),(-10,0,0,1,2),(-10,0,1,2,1),
       (0,3,0,2,3),(3,6,0,2,2)]
controls="""570 10 200 9980 0 -5040  11410 0 0 0 0 0  0 0 0 0 0 -5010  0 0 0 0 0 0
33980 30 560 10920 0 -6860  34960 0 0 0 0 -20  13940 0 0 0 0 -5810  26980 0 0 0 5050 0
-50 0 0 0 0 0  0 0 0 0 0 0  0 0 0 0 0 0  0 0 0 0 0 0
36450 3180 7180 16220 0 -10340  36760 0 0 0 0 -4120  19850 830 1060 1360 0 -9540  22170 0 0 0 3790 -3620

0 0 0 0 0 0  0 0 0 0 0 0  1100 0 0 0 0 0  0 0 0 0 0 0
0 0 0 0 0 0  0 0 0 0 0 0  0 0 0 0 0 0  0 0 0 0 0 0
0 0 0 0 0 -4380  0 0 0 0 0 0  3170 0 0 0 0 0  4340 0 0 0 0 0
-1930 0 0 0 0 0  0 0 0 0 0 0  10410 0 0 0 0 0  15410 0 0 0 0 0
-1680 0 0 0 0 0  5220 0 0 0 0 0  10390 0 0 0 0 0  19650 0 0 0 0 0
5320 0 0 0 0 -770  15020 0 0 0 0 0  15790 140 150 170 0 -980  20920 0 0 0 0 -360

1045 1 0 930 0 -5337  0 0 0 0 0 0  13289 0 0 0 0 -1222  4901 0 0 0 0 0
257 0 0 0 4434 -3881  12775 0 0 0 689 0  9727 0 0 0 14060 -2168  21183 0 0 0 0 0
2090 404 446 493 0 -2272  16863 0 0 0 0 -186  16050 164 152 141 0 -1420  19589 97 74 57 0 -744
7732 1312 2292 4005 2812 -5803  20837 0 0 0 970 -2930  25881 1482 1887 2403 9587 -5073  26257 1286 1374 1469 9489 -2867

12076 0 0 0 0 0  0 0 0 0 0 0  11652 0 0 0 0 0  0 0 0 0 0 0
12080 0 0 0 0 0  40 0 0 0 0 0  16 0 0 0 0 0  0 0 0 0 0 0
0 0 0 0 0 -844  11316 0 0 0 0 0  12992 0 0 0 0 -1932  30448 0 0 0 0 0
11676 0 0 0 8656 0  21220 0 0 0 0 0  11500 0 0 0 1804 0  25164 0 0 0 0 0
10416 0 0 0 0 0  17596 0 0 0 0 0  13964 0 0 0 0 0  12800 0 0 0 0 0
10272 0 0 0 0 -16  3760 0 0 0 0 0  12196 0 0 0 0 0  24 0 0 0 0 0
16332 84 128 200 0 -1152  28360 380 280 208 0 0  29464 108 156 232 0 -1528  38808 612 476 376 0 -20
23416 1836 2300 2884 0 -2364  27716 1212 864 620 0 0  28604 2440 2856 3348 0 -2684  35796 1088 880 712 0 -180

11510 0 0 0 0 0  0 0 0 0 0 0  14150 0 0 0 0 0  2390 0 0 0 0 0
7930 0 0 0 0 -1420  27720 0 0 0 0 0  42070 0 0 190 0 -4540  43840 0 0 0 0 0
12360 0 0 0 0 -170  8530 0 0 0 0 0  9070 0 0 0 0 -2270  15180 0 0 0 0 0
13250 0 0 0 0 0  8780 0 0 0 0 0  15390 0 0 0 0 0  10330 0 0 0 0 0
13530 0 0 0 0 -1450  30970 120 80 60 0 0  8630 0 0 0 0 -2230  30850 0 0 0 0 0
53880 1530 1690 1880 0 -4390  44590 860 620 450 0 0  92880 1500 2030 2760 0 -5800  64650 0 0 0 0 0"""
# End input

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b):
    return [a[i-2]*b[i-1]-b[i-2]*a[i-1] for i in range(3)]
def flip(v): return v[0],-v[1],-v[2]
c,r,s,t=[[F(x,d),F(y,d),F(z,d)] for x,y,z,d in normals]
N=[c,flip(c),r,s,t,flip(t),flip(s),flip(r)]
require(all(dot(a,a)==1 for a in N) and dot(c,cross(r,s)), 'certificate test 1')
vertices={}
for I in combinations(range(8),3):
    a,b,d=[N[i] for i in I]
    h=dot(a,cross(b,d))
    if not h: continue
    v=[sum(w)/h for w in zip(cross(a,b),cross(b,d),cross(d,a))]
    vals=[dot(u,v) for u in N]
    if max(vals)<=1:
        require(I==tuple(i for i in range(8) if vals[i]==1), 'certificate test 2')
        vertices[frozenset(I)]=v
require(set(vertices)=={frozenset([i,2+j,2+(j+1)%6])
                       for i in range(2) for j in range(6)}, 'certificate test 3')
edges=[I for I in combinations(vertices,2) if len(I[0]&I[1])==2]
V=sum(abs(dot(N[k],cross(vertices[i],vertices[j])))/6
      for i,j in edges for k in i&j)
print("strict vertices, edges, V",len(vertices),len(edges),V)
require(V==F(2365955438768416186138533499079509426536644438851540881,
            342521940393138428476247647197013431019597633917165824), 'certificate test 4')
z,t=F(9009,5000),F(241,500)
tests=[(F(20059,20000)*V)**2<48,z*z>3,z**3-z*z-2*z+1<0,
       4/z**2-1<t*t,(14*t)**2<48,3*(2*F(7,3)*t)**2<16]
print("(1.00295V)^2<48, z^2>3, z^3-z^2-2z+1<0, 4/z^2-1<t^2,",
      "(14t)^2<48, 3(14t/3)^2<16",*tests)
require(len(edges)==18 and all(tests), 'certificate test 5')

deg=(22,24,4,4)
def expand(cost,rho):
    p,y,x,B,s,L=fmpq_mpoly_ctx.get("p y x B s L".split()).gens()
    q,H,S,m=(1-p)*y,1-B,1+p*p/3,R(57,100)
    a=1+(q*q-p*p)/3
    M,X,w=(2+a)/6,B+H*x,R(1,5)+2*B
    I=(-1,1)
    A={i:a+2*i*p/3 for i in I}
    b={i:2-a+2*i*q/3 for i in I}
    end={i:A[i]*((1-i*p/3)**2+q*q/3)/8 for i in I}
    lat={i:rho*((1+i*q)**2-25*q*q/22)/12 for i in I}
    D=1+p+(1-p)*y*y/3
    u,v=A[1],D-2*p/3
    G,both=u*v,b[1]*b[-1]
    Y=D**2*G
    delta=Y**2*both
    base=delta/D**2
    r=p*(1+p+(1-p)*y*y)/3
    Z=r-y*s
    d=(D*(1-x))**2-Z**2
    def norm(i,j):
        h=D*i-2*p*y*j/3
        return (h*s+G*j)**2+h*h*L
    def face(i,j):
        return ((3+3*p*p-q*q)*i*i+4*p*q*i*j+(3+3*q*q-p*p)*j*j)/9
    def T(i,j):
        def at(h,k): return i*(h*(1+p*k)-q/3)+j*(k*(1+q*h)-p/3)
        def E(l,h): return (l*l+l*h+h*h)/3
        t=base*(norm(i,j)+2*H*d*face(i,j))
        for k in I:
            t-=base*norm(-q,k+p)/A[k]*E(at(-1,k),at(1,k))/4
            t-=base*norm(k+q,-p)/b[k]*E(at(k,-1),at(k,1))/4
        return t
    plus,minus=u*u,(1-p*p)*v*v
    K=Y*(cost*M+(R(33,20)+11*B/4)*(X+B*a/2)
         +(R(33,20)+3*B)*(X*X-B*M+B*B*a/2)-m*(H*a/2-M)
         -w*H*a-S*(2*face(0,1)-sum(end[i]+b[i]*lat[i] for i in I)))
    K+=w*H*D*((plus+minus)*D*(1-x)+(plus-minus)*Z)/2-m*H*G*Z**2
    P=H*d*G*both*K-S*base*norm(0,1)/2
    for i in I:
        P+=S*base*(end[i]*((Z+i*D)**2+y*y*L))+S*base*norm(i+q,-p)*lat[i]/b[i]
    shift=G*y*y*s*s+(w*D*(plus-minus)/(4*m)-2*r*G)*y*s
    f=m*H*H*both
    t,h=T(1,0),T(0,1)
    polys=[P-f*shift**2,base*(D*D*x*x+y*y*L-B*d),
           -t,t+h-T(1,1),-h,4*base*H*d/9,-2*f*shift*Y,-f*Y**2]
    entries=[(k,1,a) for k,a in enumerate(polys)]+[(0,0,delta)]
    entries+=[(k,5,delta*G/D) for k in (0,5)]
    den=lcm(*(int(c.q) for _,_,a in entries for c in a.coeffs()))
    arr=np.zeros(tuple(n+1 for n in deg)+(8,6),object)
    for k,j,a in entries:
        require(all(t<=n for t,n in zip(a.degrees(),deg)), 'certificate test 6')
        for powers,c in a.terms():
            i=tuple(map(int,powers))
            offset={(0,0):0,(1,0):1,(2,0):2,(0,1):3}[i[4:]]
            require(j==1 or not offset, 'certificate test 7')
            arr[i[:4]+(k,j+offset)]=int(c.p)*(den//int(c.q))
    return arr

def transform(a,k,l,h,d):
    n=deg[k]
    u=np.moveaxis(a,k,0)
    v=np.zeros_like(u)
    for j in range(n+1):
        for i in range(n+1):
            t=sum(comb(j,b)*l**(j-b)*h**b*comb(n-j,i-b)
                  for b in range(min(i,j)+1))*d**(n-j)
            if t: v[i]+=u[j]*t
    return np.moveaxis(v,0,k)

for r,s,t,u in pairs:
    digest=sha256()
    print(R(r,s),R(t,u))
    pre=transform(transform(expand(R(r,s),R(t,u)),0,0,1,1),3,0,1,3)
    for number,(box,block) in enumerate(zip(boxes,controls.split("\n\n"),strict=True),1):
        l,h,a,b,j=box
        A=transform(transform(pre,2,l,h,16),1,a,b,2)
        data=list(map(int,block.split()))
        require(len(data)==48*(j+1), 'certificate test 8')
        out=np.zeros((24,25+j,6,6,6),object)
        for m,idx in enumerate(product(range(2),range(j+1),range(2),range(2))):
            z,i,k,w,v,e=data[6*m:6*m+6]
            require(min(i,w,v)>=0 and i*w>=k*k, 'certificate test 9')
            region=tuple(slice(t,t+n+1) for t,n in zip(idx,deg))
            for f,c in enumerate([10**8,10000*z,10000*i,10000*k,10000*w,
                                  10000*v,10000*e,e*e]):
                if c: out[region]+=A[...,f,:]*(comb(j,idx[1])*c)
        good=zero=0
        for row in out.reshape(-1,6):
            d,c,b,a,L,f=row
            g=gcd(*row) or 1
            digest.update(str(tuple(t//g for t in row)).encode())
            if d>0 and a>0 and L>0 and 3*L*(4*c*a-b*b)>a*f*f: good+=1
            if d==c==b==a==L==f==0: zero+=1
        bad=out.size//6-good-zero
        print(number,"strict zero failed",good,zero,bad,flush=True)
        require(bad==0, 'certificate test 10')
    print(digest.hexdigest())
