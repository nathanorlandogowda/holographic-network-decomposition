import sys; sys.argv=['x','5','0']
exec(open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'check_literal_independent.py')).read().split('bad=0')[0])
import itertools
from fractions import Fraction as F
# terms 0,1,2 ; bulk 3..8
# 0-3-1 (pair 01), 1-4-2 (pair 12), pocket {5,6} attached at 3 (useful vertex of pair 01), pocket {7} at terminal 2 with parallel edges,
# terminal-terminal edge 0-2, terminal-free component {8,9} 
E=[(0,3),(3,1),(1,4),(4,2),(3,5),(5,6),(6,3),(2,7),(2,7),(0,2),(8,9),(8,9)]
cap=[F(x) for x in [2,1,3,1,5,4,7,9,2,1,6,6]]
nV=10; terms=[0,1,2]
G,paths=useful_paths(nV,terms,E,cap); useful=set(k for _,_,es in paths for k in es)
print("useful",sorted(useful),"pockets",pockets(nV,terms,E,cap,G))
for fix,pairs in [((1,2),None),((0,1),None),((0,2),None)]:
  pcs={}
  for e in useful:
    p=[p for p in paths if e in p[2]][0]; c=pcs.setdefault((p[0],p[1]),[F(0)]*len(E))
    c[e]+=cap[e]
  for f in range(len(E)):
    if f not in useful: pcs[fix][f]+=cap[f]
  ok=all((lambda Sp,b: all(Sp[T]==Sp[min((T for T in b if b[T]),key=len)]*b[T] for T in b))(cutfun(nV,terms,E,c),bell(terms,i,j)) for (i,j),c in pcs.items())
  print(fix,ok)
