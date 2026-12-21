import sys; sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import v3
from v3 import *
import itertools, time
v3.out=[]
def star_ray(w):
    n=len(w); tot=sum(w)
    return {T:F(min(sum(w[i] for i in range(n) if (T>>i)&1), tot-sum(w[i] for i in range(n) if (T>>i)&1))) for T in Tmasks(n)}
def norm(w):
    from math import gcd
    from functools import reduce
    g=reduce(gcd,w); return tuple(x//g for x in w)
for n,maxw in [(6,2),(7,2)]:
    g=Hn4(n); S=g.cutvals(); S5=H9(1).cutvals()
    ok=True
    for T in Tmasks(n):
        Tfull=T  # mask over terminals 0..n-1; last terminal is A_{n-1}, T excludes it
        in3=(T>>3)&1
        bell=sum(1 for k in range(5,n) if in3!=((T>>k)&1))
        T5=T&31
        if T5>=16: pass
        # S_H9 of T5 (mask over 5 terminals); S5 keyed by masks without terminal 4
        s5=S5[T5] if not (T5>>4)&1 else S5[31^T5]
        if S[T]!=s5+bell: ok=False
    P(f"n={n}: H_{n+4} |V|={g.nv} |E|={len(g.edges)}; S(T)=S_H9(T cap [5]) + #Bell(3,A_k) cut for all {2**(n-1)-1} bipartitions:",ok)
    # restricted ray sets
    emb={}
    for nm,v in ray_vectors5().items():
        emb["emb_"+nm]={T:(v[T&31] if not (T&31)>=16 else v[31^(T&31)]) if False else None for T in Tmasks(n)}
    # build embedded rays properly: ray on parties 0..4, zero on others, as function on subsets of n parties
    def emb_ray(v5):
        r={}
        for T in Tmasks(n):
            T5=T&31
            if T5==0: r[T]=F(0); continue
            if T5==31: r[T]=F(0); continue
            r[T]=v5[T5] if not (T5>>4)&1 else v5[31^T5]
        return r
    rays={"E_"+k:emb_ray(v) for k,v in ray_vectors5().items()}
    for k in range(5,n):
        w=[0]*n; w[3]=1; w[k]=1; rays[f"Bell3_{k}"]=star_ray(w)
    t1=time.time(); P(f"  restricted rays (20 embedded + Bell(3,A_k) k>=5): {len(rays)}")
    r=min_blowup(g,rays); P("   t* =",r[0],"~",F(r[0]).limit_denominator(1000),f"({time.time()-t1:.1f}s)")
    # bigger family: all stars with integer weights 0..maxw
    seen=set(); big={}
    for w in itertools.product(range(maxw+1),repeat=n):
        if sum(1 for x in w if x>0)<2: continue
        w=norm(w)
        if w in seen: continue
        seen.add(w); big["star"+"".join(map(str,w))]=star_ray(list(w))
    # dedupe identical vectors
    uniq={}; 
    for k,v in big.items(): uniq[tuple(v[T] for T in Tmasks(n))]=k
    big={k:big[k] for k in uniq.values()}
    P(f"  generous family: all star networks with weights in 0..{maxw}: {len(big)} distinct ray-vectors (includes all Bells, PT4s, Star2s, PT6...)")
    t1=time.time(); r=min_blowup(g,big); P("   t* =",r[0],"~",F(r[0]).limit_denominator(1000),f"({time.time()-t1:.1f}s)")
open("out_item4.txt","w").write("\n".join(v3.out))
