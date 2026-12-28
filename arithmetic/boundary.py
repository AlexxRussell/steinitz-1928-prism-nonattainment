"""Additional exact tests for the comparison and extreme data.
Standard Python, with unconditional tests. Reads no certificate computations.
"""
from fractions import Fraction as Q
from itertools import combinations

def require(test, label):
    if not test:
        raise AssertionError(label)

rows=[(393,0,8576,8585),(18602,12039,2358,22283),(-917,8484,-1572,8677),(-10349,5122,3406,12039)]
def flip(row): return (row[0],-row[1],-row[2],row[3])
c,r,s,t=rows
hs=[c,flip(c),r,s,t,flip(t),flip(s),flip(r)]
for u,v,w,d in hs:require(d>0 and u*u+v*v+w*w==d*d, 'boundary test 1')

def solve(rows):
    # Gauss-Jordan with integer plane equations.
    A=[list(map(Q,r)) for r in rows]
    for j in range(3):
        pivots=[i for i in range(j,3) if A[i][j]]
        if not pivots:return None
        k=pivots[0]
        A[j],A[k]=A[k],A[j]
        A[j]=[v/A[j][j] for v in A[j]]
        for i in range(3):
            if i!=j:A[i]=[v-A[i][j]*w for v,w in zip(A[i],A[j])]
    return tuple(r[-1] for r in A)

def diff(a,b):return tuple(p-q for p,q in zip(a,b))
def dot(a,b):return sum(p*q for p,q in zip(a,b))
def signed(a,b,c):
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))

def check(planes):
    feasible={}
    slack=[]
    count=0
    independent=0
    for triple in combinations(range(8),3):
        count+=1
        pt=solve([planes[i] for i in triple])
        if pt is None: continue
        independent+=1
        gaps=[(a[3]-dot(a[:3],pt))/a[3] for a in planes]
        if min(gaps)<0:continue
        require([i for i,g in enumerate(gaps) if not g]==list(triple), 'boundary test 2')
        slack.extend(g for g in gaps if g)
        feasible[frozenset(triple)]=pt
    require(count==56, 'boundary test 3')
    def v(i,j):return feasible[frozenset([i,2+j%6,2+(j+1)%6])]
    require(len(feasible)==len(set(feasible.values()))==12, 'boundary test 4')
    caps=[[v(i,j) for j in range(6)] for i in range(2)]
    sides=[[v(0,j-1),v(0,j),v(1,j),v(1,j-1)] for j in range(6)]
    # Fan from the first vertex on each face. Check common orientation.
    vol=0
    for face in caps+sides:
        parts=[signed(face[0],face[k],face[k+1]) for k in range(1,len(face)-1)]
        require(all(p*parts[0]>0 for p in parts), 'boundary test 5')
        vol+=abs(sum(parts))/6
    lengths={}
    for i,j in combinations(feasible,2):
        if len(i&j)==2:
            delta=diff(feasible[i],feasible[j])
            lengths[tuple(sorted(i&j))]=dot(delta,delta)
    require(len(lengths)==18, 'boundary test 6')
    return vol,independent,min(slack),lengths

V,n,slack,lengths=check(hs)
require(V==Q(2365955438768416186138533499079509426536644438851540881,
            342521940393138428476247647197013431019597633917165824), 'boundary test 7')
margin=48-(Q(20059,20000)*V)**2
print('independent triples',n,'V',V)
print('minimum slack',slack,'squared length c,t-prime',lengths[0,5])
print('shortest edges',[k for k,v in lengths.items() if v==min(lengths.values())])
print('margin',margin)
require(margin>0 and slack>0 and min(lengths.values())>0, 'boundary test 8')
require(slack>Q(48,100000) and margin>Q(33,100000), 'boundary test 9')
require(min(lengths.values())==lengths[0,5]==lengths[1,4], 'boundary test 10')
require(Q(6,10000)**2<lengths[0,5]<Q(7,10000)**2, 'boundary test 11')
# A deliberate relabelling must fail the incidence test.
wrong=hs.copy()
wrong[2],wrong[3]=wrong[3],wrong[2]
try:check(wrong)
except (AssertionError,KeyError):pass
else:raise AssertionError('noncyclic labelling passed')

# Regular prism, p=y=x=B=0, e perpendicular f, W=1.
# P=C0+C2*s^2+C3*ell^2-ell/sqrt(3), at ell=sqrt(3)
# and at its unrestricted minimum.
for cost,rho in [(Q(20059,10000),Q(1)),(Q(7,3),Q(19,20))]:
    c=cost/2-Q(2,3)+rho/6
    a=rho/6
    at_hex=c+3*a-1
    least=c-1/(12*a)
    require(at_hex==cost/2-2*(1-rho)/3-1 and at_hex>=least>0, 'boundary test 12')
    if rho==1: require(least==Q(59,20000), 'boundary test 13')
    print('regular prism gap and unrestricted minimum',at_hex,least)
# In the polygon calculation test a square. For normals of a square
# at 90 degrees, Lh consists of the sum of the two neighbours.
for i,j,k in [(2,3,-7),(0,-15,9),(-2,2,5)]:
    h=[i+j,-i+k,i-j,-i-k]
    L=[h[r-1]+h[(r+1)%4] for r in range(4)]
    require(sum(L)==0 and dot(h,L)==-8*i*i, 'boundary test 14')
    require((not any(L))==(i==0), 'boundary test 15')
print('translation quotient test passed')
