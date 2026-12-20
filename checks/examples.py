"""Independent exact checks in dimensions 3 and 4, plus finite rank and spectrum tests."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
import json

def b(s,r):
    return F(max(r-s,0),2*s*r*r)

def by_scan(s,t,d):
    return max(b(s,r)+b(s,u) for r in range(1,min(d,t+1))
               for u in range(1,min(t,d-r)+1))
def by_formula(s,t,d):
    one=b(s,min(d-1,t,2*s))
    if d<2*s+2:
        return one
    total=min(d,2*t,4*s)
    return max(one,b(s,total//2)+b(s,total-total//2))

def rank_tests():
    result=0
    for d in range(3,25):
        for s in range(1,d-1):
            for t in range(s+1,d+2):
                actual=by_scan(s,t,d)
                assert by_formula(s,t,d)==actual
                assert (actual==F(1,4*s*s))==(d>=4*s and t>=2*s)
                assert actual<=F(1,4*s*s)
                if s==d-2:
                    assert actual==F(1,2*(d-2)*(d-1)**2)
                result+=1
    return result

def sparse_tests():
    """Exhaust the coordinate supports up to length seven on a small integer grid."""
    result=0
    for r in range(2,8):
        for s in range(1,r):
            for raw in combinations_with_replacement(range(1,5),r):
                x=[F(i,sum(raw))for i in reversed(raw)]
                k=0
                while x[k]*(s-k)>sum(x[k:]):
                    k+=1
                c=sum(x[k:])/(s-k)
                z=x[:k]+[c]*(r-k)
                top=sum(v*v for v in z[:s])
                assert sum(a*t for a,t in zip(x,z))==top
                assert sum(x[k:])/c==s-k and max(x[k:])<=c
                assert top==max(sum(z[j]**2 for j in J)for J in combinations(range(r),s))
                gap=top-sum(v*v for v in x)
                assert 0<=gap<=(F(1,s)-F(1,r))*(1-F(k*(r-s),s*(r-k)))
                result+=1
    return result

# Gaussian integers. A projector below is stored with a common denominator of two.
def add(x,y):
    return x[0]+y[0],x[1]+y[1]
def mul(x,y):
    return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def conj(x):
    return x[0],-x[1]
def scale(k,x):
    return k*x[0],k*x[1]
def spectral(d,block,axis):
    """Twice each of the three projections of an extended Pauli observable."""
    a,b0=block
    def twice(e,i,j):
        if e==0:
            return (2*int(i==j and i not in block),0)
        if i not in block or j not in block:
            return (0,0)
        if i==j:
            return (1+e*(1 if i==a else -1)*int(axis=='z'),0)
        return (e*int(axis=='x'),e*(1 if i==b0 else -1)*int(axis=='y'))
    return {e:[[twice(e,i,j)for j in range(d)]for i in range(d)]for e in [-1,0,1]}

def build(d,blocks):
    """Tensor entries of 48 times the normalized sum, with 2**p=6."""
    C={k:(0,0)for k in product(range(d),repeat=4)}
    for block in blocks:
        for axis in 'xyz':
            E=spectral(d,block,axis)
            for x,y in product(E,repeat=2):
                gap=[0,1,6][abs(x-y)]
                for i,j,k,l in C:
                    entry=mul(E[x][i][k],conj(E[y][j][l]))
                    C[i,j,k,l]=add(C[i,j,k,l],scale(gap,entry))
    return C
def tensor_tests(d,blocks):
    C=build(d,blocks)
    for (i,j,k,l),entry in C.items():
        target=0
        for R in blocks:
            if i in R and j in R:
                target+=48*(i==k and j==l)-24*(i==j and k==l and k in R)
            elif (i in R)!=(j in R):
                target+=12*(i==k and j==l)
        assert entry==(target,0)
    def q(X):
        tr=(0,0)
        for (i,j,k,l),v in C.items():
            tr=add(tr,mul(v,mul(X[k][i],conj(X[l][j]))))
        assert tr[1]==0
        return F(-tr[0],96)
    def diag(y):
        return [[(y[i] if i==j else 0,0)for j in range(d)]for i in range(d)]
    # Difference of two reduced states times two.
    witness=[1,1,-2]if d==3 else [1,1,-1,-1]
    assert q(diag(witness))/4==F(-len(blocks),8)
    checked=0
    for i,j in combinations(range(d),2):
        for phase in [(1,0),(0,1),(-1,0),(0,-1)]:
            X=diag([0]*d)
            X[i][j],X[j][i]=phase,conj(phase)
            assert q(X)>=0
            checked+=1
    return dict(d=d,entries=len(C),phase_tests=checked,loss=str(-q(diag(witness))/4))

def order_tests():
    assert 15**10<2*14**10
    assert F(5,16)**10<F(3474,10000)**11
    assert F(5,8)**10<F(6523,10000)**11
    assert 3474+6523<10000
    assert 2**12*34**287<35**287
    assert F(7,12)**287>F(596089,10**6)**299
    assert F(7,18)**287>F(403912,10**6)**299
    assert 596089+403912>10**6
    return "8 integer comparisons passed"
if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    print(json.dumps(dict(ranks=rank_tests(),spectra=sparse_tests(),
                          tensors=[tensor_tests(3,[(0,1)]),tensor_tests(4,[(0,1),(2,3)])],
                          exponents=order_tests()),indent=2))
