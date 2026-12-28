"""Independent, rational Newton replay of the printed certificate.
Run with Python 3.12 (standard library) in the directory containing certificate.py.
Reads only the Input literal assignments. No execution of the manuscript.
"""
import ast
from hashlib import sha256
from itertools import product
from math import comb, factorial, gcd, lcm, prod
from pathlib import Path
from fractions import Fraction as Q

def require(test, label):
    if not test:
        raise AssertionError(label)
degree = 22, 24, 4, 4
start = 2, 4, -2, -4
sides = (1,-1)
base = (Q(20059,10000),Q(7,3))
rho = (Q(1),Q(19,20))
m = Q(57,100)

def input_data():
    body = Path(__file__).with_name('certificate.py').read_bytes().split(b'# Input\n')[1].split(b'# End input')[0]
    inputs = {n.targets[0].id:ast.literal_eval(n.value) for n in ast.parse(body).body}
    require(inputs['pairs'] == [(20059,10000,1,1),(7,3,19,20)], 'interpolate test 1')
    require(inputs['boxes'] == [(-22,-10,0,2,1),(-10,0,0,1,2),(-10,0,1,2,1),(0,3,0,2,3),(3,6,0,2,2)], 'interpolate test 2')
    print('input sha256',sha256(body).hexdigest(),flush=True)
    blocks = [list(map(int,b.split())) for b in inputs['controls'].split('\n\n')]
    require(len(blocks)==5, 'interpolate test 3')
    rows = [[tuple(b[k:k+6]) for k in range(0,len(b),6)] for b in blocks]
    for (*_,j),controls in zip(inputs['boxes'],rows):
        require(len(controls)==8*(1+j), 'interpolate test 4')
        for _,a,c,b,v,_ in controls:
            require(a>=0 and b>=0 and v>=0 and a*b>=c*c, 'interpolate test 5')
    return list(zip(inputs['boxes'],rows))

def samples(p,y):
    """Evaluate (16) before clearing. Recover the change of coordinates
    by solving for w via the difference of the two edge covectors."""
    p,y=Q(p),Q(y)
    q=(1-p)*y
    top={i:(1+i*p)*(1-i*p/3)+q*q/3 for i in sides}
    side={i:(1+i*q)*(1-i*q/3)+p*p/3 for i in sides}
    a=sum(top.values())/2
    M=(2+a)/6
    S=1+p*p/3
    G={i:top[i]/(1+i*p) for i in sides}
    edge={i:(-q/top[i],(i+p)/top[i]) for i in sides}
    fplus,fminus=edge[1][1],edge[-1][1]
    eplus,eminus=edge[1][0],edge[-1][0]
    g=2/(fplus-fminus)
    j=g*(eplus-eminus)/2
    r=g*(fplus+fminus)/2
    t=fminus*j-eminus
    require(t==fplus*j-eplus and t, 'interpolate test 6')
    D=y/t
    require(D==1+p+(1-p)*y*y/3 and g*D==top[1]*G[-1], 'interpolate test 7')
    delta=D**4*(top[1]*G[-1])**2*side[1]*side[-1]
    require(delta!=0, 'interpolate test 8')

    def tangent(u,v):
        def f(i,k): return u*(i*(1+p*k)-q/3)+v*(k*(1+q*i)-p/3)
        # Signed triangle moments along the diagonal. Linear interpolation on edges.
        aa,bb=f(1,1),f(-1,-1)
        def integral(i):
            cc=f(i,-i)
            return (1+i*(q-p))*((aa+bb+cc)**2+aa*aa+bb*bb+cc*cc)/24
        mean=sum(integral(i) for i in sides)
        require(9*mean==u*u*(3+3*p*p-q*q)+v*v*(3+3*q*q-p*p)+4*u*v*p*q, 'interpolate test 9')
        def moment(a,b):return ((a+b)/2)**2+(a-b)**2/12
        return mean, {i:moment(f(-1,i),f(1,i)) for i in sides}, {i:moment(f(i,1),f(i,-1)) for i in sides}

    directions=[(1,0),(0,1),(1,-1)]
    means={uv:tangent(*uv) for uv in directions}
    end={i:top[i]*means[(0,1)][1][i]/8 for i in sides}
    lat={i:((1+i*q)**2-Q(25,22)*q*q)/12 for i in sides}
    def geometry(s,L):
        # Coordinates of e and f in the normalized w basis are
        # (s,ell) and (g-j*s,-j*ell).
        def norm(u,v):return (u*s+v*(g-j*s))**2+L*(u-j*v)**2
        def quadratic(uv):
            F,A,B=means[uv]
            e=sum(norm(-q,i+p)*A[i]/top[i]+norm(i+q,-p)*B[i]/side[i] for i in sides)
            return norm(*uv)-e/4,2*F
        z=r-t*s
        for i in sides:
            require(norm(*edge[i])==(z+i)**2+t*t*L, 'interpolate test 10')
        j0=norm(0,1)/2-sum(end[i]*norm(*edge[i]) for i in sides)
        j1=2*means[(0,1)][0]-sum(end.values())
        l0=sum(lat[i]*norm(i+q,-p)/side[i] for i in sides)
        l1=sum(lat[i]*side[i] for i in sides)
        return s,L,z,[quadratic(uv) for uv in directions],j0,j1,l0,l1

    probes=[geometry(Q(s),Q(L)) for s,L in [(0,0),(1,0),(-1,0),(0,1),(2,7),(-2,1)]]
    for xx,BB in product(range(-2,3),range(-4,1)):
        x,B=Q(xx),Q(BB)
        H=1-B
        X=1-H*(1-x)
        I1=X+B*a/2
        I2=X*X+B*(B*a/2-M)
        def common(z):
            d={i:H*(1-x-i*z) for i in sides}
            I3=((d[-1]-d[1])/2)**2/H+H*a/2-M
            I4=sum(top[i]*d[-i]/G[-i] for i in sides)/2-H*a
            return (Q(33,20)+Q(11,4)*B)*I1+(Q(33,20)+3*B)*I2-m*I3+(Q(1,5)+2*B)*I4
        # K'(r) is the symmetric difference at r with step 1.
        k=(common(r+1)-common(r-1))/(4*m*H)-r
        def evaluate(s,L,z,T,j0,j1,l0,l1):
            d=(1-x-z)*(1-x+z)
            h=H*d
            val=common(z)
            def constant(b):
                J=S*(j0+h*j1-rho[b]*(l0+h*l1))
                return h*(val+base[b]*M)-J
            def square(shift):return -m*H**2*((r-z)**2+k*(r-z)+shift)**2
            w=square(0)
            wm,wp=square(-1),square(1)
            tt,uu,vv=[u+v*h for u,v in T]
            return (constant(0)+w,constant(1)+w,x*x+t*t*L-B*d,
                    -tt,vv-tt-uu,-uu,4*h/9,(wp-wm)/2,(wp+wm)/2-w)
        row=[delta,delta*g]
        for f0,fp,fm,fl,fr,fn in zip(*(evaluate(*probe) for probe in probes)):
            c1=(fp-fm)/2
            c2=(fp+fm)/2-f0
            c3=fl-f0
            require(fr==f0+2*c1+4*c2+7*c3 and fn==f0-2*c1+4*c2+c3, 'interpolate test 11')
            row.extend(delta*v for v in (f0,c1,c2,c3))
        require(len(row)==38 and all(isinstance(v,Q) for v in row), 'interpolate test 12')
        yield row

def grid():
    data=[v for p,y in product(range(2,25),range(4,29)) for v in samples(p,y)]
    require(len(data)==14375, 'interpolate test 13')
    den=1
    for line in data:
        for x in line: den=lcm(den,int(x.denominator))
    for n,line in enumerate(data):
        data[n]=tuple(int(v.numerator)*(den//int(v.denominator)) for v in line)
    print('grid',len(data),'common denominator',den,flush=True)
    return data

def newton(axis,l,h,den):
    # Difference order k enters as Delta^k f(0)/k! times
    # product_{i<k} (z-start-i). Use a common n!*den^n.
    n=degree[axis]
    table=[[0]*(n+1) for _ in range(n+1)]
    factor=[1]
    for k in range(n+1):
        gain=factorial(n)//factorial(k)*den**(n-k)
        coeff=[0]*(n+1)
        for i,c in enumerate(factor):
            for j in range(n-k+1):
                coeff[i+j]+=c*comb(n-k,j)*gain
        for r,z in enumerate(coeff):
            for i in range(k+1):
                table[r][i]+=z*(-1)**(k-i)*comb(k,i)
        t=den*(start[axis]+k)
        factor=[(l-t)*a+(h-t)*b for a,b in zip(factor+[0],[0]+factor)]
    # Reproduce every power at its elevated degree (including the endpoints).
    for k in range(n+1):
        for row,w in enumerate(table):
            s=sum(c*(start[axis]+i)**k for i,c in enumerate(w))
            expected=sum(comb(k,t)*l**(k-t)*h**t*comb(n-k,row-t) for t in range(min(row,k)+1))
            require(s==factorial(n)*den**(n-k)*expected, 'interpolate test 14')
    return table

def convert(data,axis,l,h,den):
    transform=newton(axis,l,h,den)
    stride=prod(x+1 for x in degree[axis+1:])
    block=stride*(degree[axis]+1)
    out=[None]*len(data)
    for t in range(0,len(data),block):
        for offset in range(t,t+stride):
            slab=list(zip(*data[offset:offset+block:stride]))
            for i,weights in enumerate(transform):
                out[offset+i*stride]=tuple(sum(a*b for a,b in zip(line,weights) if a and b) for line in slab)
    return out

def accumulate(grid,j,controls,digests):
    # Scatter each coefficient with all applicable control shifts. Both
    # phases share the seven adjustment polynomials.
    size=25+j
    acc=[[0]*10 for i in range(24*size*36)]
    masks=[]
    for idx,control in zip(product(range(2),range(j+1),range(2),range(2)),controls,strict=True):
        p,y,x,B=idx
        coeff=[10000*z for z in control]+[control[-1]**2]
        active=[(10+4*i,w) for i,w in enumerate(coeff) if w]
        masks.append((((p*size+y)*6+x)*6+B,comb(j,y),active,control[4]))
    for (p,y,x,B),values in zip(product(range(23),range(25),range(5),range(5)),grid,strict=True):
        first=((p*size+y)*6+x)*6+B
        for shift,mult,active,nu in masks:
            target=acc[first+shift]
            target[0]+=mult*values[0]*10**8
            target[1]+=mult*values[1]*(10000+nu)*10000
            for k in range(4):
                adj=sum(values[i+k]*c for i,c in active)
                target[2+k]+=mult*(10**8*values[2+k]+adj)
                target[6+k]+=mult*(10**8*values[6+k]+adj)
    counts=[]
    for phase,h in enumerate(digests):
        pos=zero=0
        for i,line in enumerate(acc):
            den,lin=line[:2]
            c,b,a,L=line[2+4*phase:6+4*phase]
            row=(den,c,b,a,L,lin)
            # Box 4 has j=3. Its first coefficient evaluates at p=y=x=B=0.
            # Only mu can be nonzero in this control and its constraint is zero.
            if j==3 and i==0:
                require(controls[0][1:]==(0,0,0,0,0), 'interpolate test 15')
                require(b==0 and a==L and lin==den, 'interpolate test 16')
                require(Q(c,den)==base[phase]/2-Q(2,3)+rho[phase]/6, 'interpolate test 17')
                require(Q(a,den)==rho[phase]/6, 'interpolate test 18')
                gap=Q(c,den)-Q(lin**2,12*den*L)
                require(gap==(Q(59,20000),Q(301,2280))[phase], 'interpolate test 19')
            if den:
                require(den>0 and a>0 and L>0, 'interpolate test 20')
                require(12*a*L*c>3*L*b*b+a*lin*lin, 'interpolate test 21')
                pos+=1
            else:
                require(not any(row), 'interpolate test 22')
                require((size-1)*36<=i<size*36, 'interpolate test 23')
                zero+=1
            div=gcd(*row) or 1
            h.update(str(tuple(val//div for val in row)).encode('ascii'))
        counts.append((pos,zero,len(acc)-pos-zero))
    require(counts[0]==counts[1], 'interpolate test 24')
    return counts

def main():
    boxes=input_data()
    digests=sha256(),sha256()
    shared=convert(convert(grid(),3,0,1,3),0,0,1,1)
    full_y=convert(shared,1,0,1,1)
    counts=[]
    for (l,h,a,b,j),controls in boxes:
        y=full_y if (a,b)==(0,2) else convert(shared,1,a,b,2)
        rows=convert(y,2,l,h,16)
        counts.append(accumulate(rows,j,controls,digests))
        print((l,h,a,b),counts[-1],flush=True)
    print('row SHA256')
    for d in digests:print(d.hexdigest())
    require([c[0] for c in counts]==[(22428,36,0),(23328,0,0),(22428,36,0),(24156,36,0),(23292,36,0)], 'interpolate test 25')

if __name__=='__main__':main()
