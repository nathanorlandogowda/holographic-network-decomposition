import sys; sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import v3
from v3 import *
v3.out=[]
g=G9_5(); S=g.cutvals(); P("G9^(5): |V|=9 |E|=",len(g.edges)); t=run("G9^(5) (terminals 0,1,2,3,4)",g)
P("  paper claims 1/18 =",float(F(1,18)))
g=G10(); P("G10: |V|=",g.nv,"|E|=",len(g.edges),"terms",g.terms); 
S=g.cutvals(); P("  entropies S(i):",[str(S[1<<i]) if i<4 else str(S[15^(1<<i)] if False else '') for i in range(4)])
run("G10",g); P("  paper claims 1/39 =",float(F(1,39)))
# deletion of 04,14,24 from G9^(5) -> isomorphic to H9(1)?
g5=G9_5(); ed=[e for e in g5.edges if (e[0],e[1]) not in [(0,4),(1,4),(2,4)]]
# H9 has terminal order [0,1,2,3,4] with deg-1 terminal at index 3; reorder terminals to [0,1,2,4,3]
g=Net(9,ed,[0,1,2,4,3]); run("G9^(5) minus {04,14,24} with terminals reordered (0,1,2,4,3)",g)
open("out_item5.txt","w").write("\n".join(v3.out))
