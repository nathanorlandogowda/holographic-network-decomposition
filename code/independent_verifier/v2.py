import sys; sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from graphs import *
out=[]
def P(*a):
    s=" ".join(str(x) for x in a); print(s); out.append(s)
x=[2,2,2,1,3]
def additive(T): return additive_r(T,x)
def r1(T): return additive_r(T,[1,1,1,0,1])
def additive_r(T,v):
    k=bin(T).count('1')
    if k>=3: T=31^T
    return sum(v[i] for i in range(5) if (T>>i)&1)
rr1=[1,1,1,0,1]; rr2=[1,1,1,1,2]
for d in [F(1),F(4,3),F(2),F(13,10)]:
    g=H9(d); S=g.cutvals()
    # S(T) for T not containing terminal 4; full table via sets
    okv=all(S[T]==additive(T) for T in Tmasks(5))
    P(f"d={d}: entropy vector matches (2,2,2,1,3) additive on all 15 bipartitions:",okv)
# explicit pair table at d=1
g=H9(1);S=g.cutvals()
P("d=1 table (T mask->S):",{T:str(S[T]) for T in Tmasks(5)})
# cut boundaries
def boundary(g,U):
    return sorted("%d%d"%(min(u,v),max(u,v)) for u,v,_ in g.edges if (u in U)!=(v in U))
for nm,U in [("U1",{0,1,5}),("U2",{0,2,6}),("U3",{1,2,7}),("W0",{0,4,5,6}),("W1",{1,4,5,7}),("W2",{2,4,6,7})]:
    P(nm,sorted(U),"delta =",boundary(g,U))
# decomposition at 4/3
idx=H9_edges_idx()
def caps(a,b,dd,p):
    c=[None]*13
    for e in idx['A']:c[e]=F(a)
    for e in idx['B']:c[e]=F(b)
    for e in idx['D']:c[e]=F(dd)
    for e in idx['P']:c[e]=F(p)
    return c
def chk(c,rv,label):
    cv=g.cutvals(c)
    eq=all(cv[T]==additive_r(T,rv) for T in Tmasks(5))
    ge=all(cv[T]>=additive_r(T,rv) for T in Tmasks(5))
    # also all 255... via cutvals brute force over all 2^9 vertex subsets (256 cuts)
    P(label,"S==target on all 15 bipartitions:",eq,">=:",ge)
    return eq
for d in [F(4,3),F(3,2),F(2),F(5)]:
    g=H9(d)
    c1=caps(F(1,2),F(1,3),F(2,3),0); c2=caps(F(1,2),F(2,3),d-F(2,3),1)
    sums=all(c1[e]+c2[e]==g.edges[e][2] for e in range(13))
    P(f"d={d}: c1+c2==c_d:",sums)
    chk(c1,rr1,f"  c1 -> r1"); chk(c2,rr2,f"  c2 -> r2")
# below 4/3: same recipe would give c1+c2 != c_d (d-2/3 + 2/3 = d fine) -- check at d=1.3 fails
g=H9(F(13,10)); c1=caps(F(1,2),F(1,3),F(2,3),0); c2=caps(F(1,2),F(2,3),F(13,10)-F(2,3),1)
P("d=1.3 same recipe:"); chk(c1,rr1,"  c1"); chk(c2,rr2,"  c2")
# t* witness
g=H9(1)
c1=caps(F(7,12),F(5,12),F(5,12),0); c2=caps(F(1,2),F(2,3),F(2,3),1)
mx=max(c1[e]+c2[e]/1 for e in range(13)); 
P("t*=1/12 witness: max_e (c1+c2)/c =",max((c1[e]+c2[e])/g.edges[e][2] for e in range(13)))
chk(c1,rr1,"  c1 >= r1?"); chk(c2,rr2,"  c2 -> r2")
open("out_item2.txt","w").write("\n".join(out))
