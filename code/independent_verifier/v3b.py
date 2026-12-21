import sys; sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import v3
from v3 import *
v3.out=[]
for cap in [None,F(10),F(3),F(100)]:
    g=pendant_norm(H9(1),cap)
    S0=H9(1).cutvals(); S1=g.cutvals()
    P(f"pendant-normalised H9(1), pendant cap={'deg(t)' if cap is None else cap}: |V|={g.nv} |E|={len(g.edges)}; entropy vector unchanged:",all(S0[T]==S1[T] for T in Tmasks(5)))
    run("   decomposition LP",g)
for d in [F(4,3)]:
    g=pendant_norm(H9(d)); run(f"pendant-normalised H9({d})",g)
open("out_item3b.txt","w").write("\n".join(v3.out))
