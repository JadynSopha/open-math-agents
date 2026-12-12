"""Construct and optionally print one explicit permutation. Uses the Python template."""
import argparse
from collections import Counter
from fractions import Fraction
import codec,formula
def path(n):
    if n<8:raise ValueError('n must be at least eight')
    if n<6000:return list(codec.record(n))
    t,r=divmod(n-6000,6720)
    m=6000+r
    network=formula.network(t)
    out=[]
    for start in codec.record(m):
        p=network.get(n-start)
        if p is None:out.append(start)
        else:out.extend(n-x for x in p)
    return out
def verify(n,p):
    if len(p)!=n or sorted(p)!=list(range(1,n+1)) or p[0]>=p[-1]:raise ArithmeticError('permutation or endpoints')
    c=Counter()
    for x,y in zip(p,p[1:]):
        d=x*x-y*y
        c[abs(d)]+=1 if d>0 else -1
    if sum(Fraction(v,k) for k,v in c.items() if v)!=0:raise ArithmeticError('weight')
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int)
    parser.add_argument('--print',action='store_true')
    args=parser.parse_args()
    p=path(args.n)
    verify(args.n,p)
    print('PASS',args.n,'endpoints',p[0],p[-1],'exact sum 0')
    if args.print:print(*p)
