"""Exact certificates for H9(d): entropy vectors, literal-reading decompositions, and path packings
for the d = 4/3 decomposition (c1 realizes r1, c2 realizes r2). Run: python -I certs.py"""
from fractions import Fraction as F
from itertools import combinations
V = range(9); TERM = [0,1,2,3,4]; BULK = [5,6,7,8]
A = ["05","06","15","17","26","27"]; B = ["45","46","47"]; D = ["85","86","87"]; P = ["38"]
def e(s): return tuple(sorted((int(s[0]), int(s[1]))))
def caps(a,b,d,p): 
    c = {}
    for s in A: c[e(s)] = F(a)
    for s in B: c[e(s)] = F(b)
    for s in D: c[e(s)] = F(d)
    for s in P: c[e(s)] = F(p)
    return c
def S(c, T):
    best = None
    for k in range(5):
        for X in combinations(BULK, k):
            U = set(T) | set(X)
            v = sum(w for (x,y),w in c.items() if (x in U) != (y in U))
            best = v if best is None or v < best else best
    return best
BIP = [T for k in (1,2) for T in combinations(TERM,k)]
def vec(c): return {T: S(c,T) for T in BIP}
def r(w): # additive vector with singleton weights w (dict)
    return {T: sum(w[i] for i in T) for T in BIP}
r1 = r({0:1,1:1,2:1,3:0,4:1}); r2 = r({0:1,1:1,2:1,3:1,4:2})
H = {d: caps(1,1,d,1) for d in (F(1),F(4,3))}
for d,c in H.items():
    v = vec(c); assert all(v[T] == r1[T]+r2[T] for T in BIP), d
print("H9(1), H9(4/3): S = r1 + r2 on all 15 bipartitions: OK")
# d = 4/3 decomposition
d = F(4,3)
c1 = caps(F(1,2),F(1,3),F(2,3),0); c2 = caps(F(1,2),F(2,3),d-F(2,3),1)
assert all(c1[k]+c2[k] == H[d][k] for k in c1)
v1, v2 = vec(c1), vec(c2)
assert all(v1[T]==r1[T] for T in BIP) and all(v2[T]==r2[T] for T in BIP)
print("d=4/3: S_c1 = r1, S_c2 = r2 exactly: OK")
# t* witness
w1 = caps(F(7,12),F(5,12),F(5,12),0); w2 = caps(F(1,2),F(2,3),F(2,3),1)
assert max(w1[k]+w2[k] for k in w1) == F(13,12)
u1, u2 = vec(w1), vec(w2)
print("t* witness: S_w1 >= r1:", all(u1[T]>=r1[T] for T in BIP), " S_w2 = r2:", all(u2[T]==r2[T] for T in BIP),
      " T with S_w1 > r1:", [T for T in BIP if u1[T]>r1[T]])
# literal-reading decompositions of H9(1)
def piece(edges): 
    c = {k: F(0) for k in H[F(1)]}
    for s in edges: c[e(s)] = F(1)
    return c
def isray(v):  # proportional to an extremal ray of Cui's n=5 cone (Bell, PT4, star 2,1,1,1,1)
    rays = []
    for i,j in combinations(TERM,2): rays.append(("Bell%d%d"%(i,j), {T: 1 if (i in T)!=(j in T) else 0 for T in BIP}))
    for z in TERM:
        rays.append(("PT4-without-%d"%z, r({t:(0 if t==z else 1) for t in TERM})))
        rays.append(("Star-heavy-%d"%z, r({t:(2 if t==z else 1) for t in TERM})))
    for name,x in rays:
        k = [v[T]/x[T] for T in BIP if x[T]]
        if all(v[T]==0 for T in BIP if x[T]==0) and k and len(set(k))==1 and k[0]>0: return name, k[0]
    return None
for name, parts in [("all-Bell", [["05","15"],["06","26"],["17","27"],["38","85","45","46","86","87","47"]]),
                    ("star+2Bell (other audit)", [["05","17","27","46","47","85","86","87","38"],["06","26"],["15","45"]])]:
    allE = sorted(sum(parts,[])); assert sorted(allE) == sorted(A+B+D+P), name
    res = [isray(vec(piece(p))) for p in parts]
    tot = {T: sum(vec(piece(p))[T] for p in parts) for T in BIP}
    print(name, res, " entropy-additive:", all(tot[T]==r1[T]+r2[T] for T in BIP))
# path certificates (lower bounds) for c1, c2 at d=4/3 on the 7 orbit representatives
def maxflow_paths(c, src, snk):
    adj = {v:set() for v in V}
    cap = {}
    for (x,y),w in c.items():
        if w>0: adj[x].add(y); adj[y].add(x); cap[(x,y)] = cap.get((x,y),0)+w; cap[(y,x)] = cap.get((y,x),0)+w
    s, t = 's', 't'; adj[s]=set(src); adj[t]=set()
    for x in src: cap[(s,x)] = F(10**6)
    for x in snk: adj[x].add(t); cap[(x,t)] = F(10**6)
    flow = {}
    def res(a,b): return cap.get((a,b),0) - flow.get((a,b),0) + flow.get((b,a),0)*0
    # simple augmenting paths on residual (exact)
    f = {}
    def r_(a,b): return cap.get((a,b),0) - f.get((a,b),0) + f.get((b,a),0)
    allv = list(V)+[s,t]
    nbr = {v:set() for v in allv}
    for (a,b) in cap: nbr[a].add(b); nbr[b].add(a)
    total = F(0)
    while True:
        prev = {s:None}; q=[s]
        while q and t not in prev:
            a=q.pop(0)
            for b in nbr[a]:
                if b not in prev and r_(a,b)>0: prev[b]=a; q.append(b)
        if t not in prev: break
        path=[t]
        while path[-1]!=s: path.append(prev[path[-1]])
        path=path[::-1]; m=min(r_(path[i],path[i+1]) for i in range(len(path)-1))
        for i in range(len(path)-1):
            a,b=path[i],path[i+1]; back=min(m,f.get((b,a),0)); f[(b,a)]=f.get((b,a),0)-back; f[(a,b)]=f.get((a,b),0)+m-back
        total+=m
    # decompose net flow into paths
    net = {}
    for (a,b),x in f.items():
        y = x - f.get((b,a),0)
        if y>0: net[(a,b)] = y
    paths=[]
    while True:
        a=s; p=[s]; seen={s}
        while a!=t:
            nxt=[b for (x,b),y in net.items() if x==a and y>0]
            if not nxt: break
            a=nxt[0]; p.append(a)
        if a!=t: break
        m=min(net[(p[i],p[i+1])] for i in range(len(p)-1))
        for i in range(len(p)-1): net[(p[i],p[i+1])]-=m
        paths.append(("-".join(map(str,p[1:-1])), m))
    return total, paths
reps = [(0,),(3,),(0,3),(0,1),(0,1,3),(0,1,2),(0,1,2,3)]
for nm,c,rv in (("c1 (realizes r1)",c1,r1),("c2 (realizes r2)",c2,r2)):
    print("==", nm, "at d=4/3 (scaled by 6 for integers)")
    for T in reps:
        Tc = [x for x in TERM if x not in T]
        key = T if len(T)<=2 else tuple(Tc)
        val, paths = maxflow_paths(c, list(T), Tc)
        assert val == rv[key], (T, val, rv[key])
        print("  T=%s | %s : value %s ; paths: %s" % ("".join(map(str,T)), "".join(map(str,Tc)), val*6,
              ", ".join("%s(%s)"%(p,m*6) for p,m in paths)))
