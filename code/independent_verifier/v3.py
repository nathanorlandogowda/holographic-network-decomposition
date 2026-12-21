import sys; sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from graphs import *
import sympy
out=[]
def P(*a):
    s=" ".join(str(x) for x in a); print(s); out.append(s); sys.stdout.flush()
rays=ray_vectors5()
# --- sanity: rays satisfy SA+MMI and are extreme (tight-constraint rank 14 of 15) ---
n=5
def Sv(v,X):  # X mask over 5 parties; pure state
    X&=31
    if X in (0,31): return 0
    if (X>>4)&1: X=31^X
    return v[X]
ineqs=[]
sub=range(1,31)
for X in sub:
    for Y in sub:
        if X&Y==0 and X<Y: ineqs.append(('SA',(X,Y)))
trip=[(X,Y,Z) for X in sub for Y in sub for Z in sub if X&Y==0 and X&Z==0 and Y&Z==0 and X<Y<Z]
def row(kind,args):
    r={}
    def add(T,c):
        T&=31
        if T in (0,31): return
        if (T>>4)&1: T=31^T
        r[T]=r.get(T,0)+c
    if kind=='SA':
        X,Y=args; add(X,1);add(Y,1);add(X|Y,-1)
    else:
        X,Y,Z=args; add(X|Y,1);add(X|Z,1);add(Y|Z,1);add(X,-1);add(Y,-1);add(Z,-1);add(X|Y|Z,-1)
    return [r.get(T,0) for T in range(1,16)]
rows=[row('SA',a) for k,a in ineqs]+[row('MMI',a) for a in trip]
ok_all=True
for nm,v in rays.items():
    vec=[v[T] for T in range(1,16)]
    vals=[sum(a*b for a,b in zip(r,vec)) for r in rows]
    viol=min(vals)
    tight=[r for r,x in zip(rows,vals) if x==0]
    rk=sympy.Matrix(tight).rank() if tight else 0
    if viol<0 or rk!=14: ok_all=False; P("RAY PROBLEM",nm,viol,rk)
P("20 rays: all satisfy SA+MMI, each has tight-constraint rank 14 (extreme):",ok_all, " count",len(rays))
def run(label,net,show=False):
    S=net.cutvals()
    r=min_blowup(net,rays)
    if r is None: P(label,"LP failed"); return None
    t,lam,caps=r
    tF=F(t).limit_denominator(1000)
    used={k:str(F(v).limit_denominator(1000)) for k,v in lam.items() if v>1e-9}
    res=f"{label}: t*={t:.9f} ~ {tF}"
    if abs(t)<1e-9:
        ok,lamF,capF,msgs=rationalize_check(net,rays,F(0),lam,caps,S)
        res+=f" | decomposable; exact rational recheck={'OK' if ok else 'FAILED '+str(msgs[:2])}; rays={used}"
    else:
        ok,lamF,capF,msgs=rationalize_check(net,rays,tF,lam,caps,S)
        res+=f" | NOT decomposable; witness at t={tF} exact recheck={'OK' if ok else 'FAILED '+str(msgs[:2])}"
    P(res); return t
if __name__=="__main__":
    P("== (a) H9(1) and deletions")
    run("H9(1)",H9(1))
    for k in range(13):
        g=H9(1); ed=[e for i,e in enumerate(g.edges) if i!=k]
        u,v,_=g.edges[k]
        run(f"  delete edge {u}{v}",Net(9,ed,[0,1,2,3,4]))
    P("== (c) thresholds")
    for d in [F(1),F(11,10),F(13,10),F(4,3),F(3,2),F(2)]:
        run(f"H9(d={d})",H9(d))
    open("out_item3ac.txt","w").write("\n".join(out))
