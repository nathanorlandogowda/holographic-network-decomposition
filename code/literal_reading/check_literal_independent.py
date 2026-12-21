import itertools, random, sys
from fractions import Fraction as F
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def cutfun(nV, terms, E, cap):
    bulk=[v for v in range(nV) if v not in terms]; S={}
    for r in range(1,len(terms)):
        for T in itertools.combinations(terms,r):
            if terms[0] not in T: continue
            best=None
            for m in range(1<<len(bulk)):
                U=set(T)|{bulk[i] for i in range(len(bulk)) if m>>i&1}
                val=sum(cap[k] for k,(a,b) in enumerate(E) if (a in U)!=(b in U))
                if best is None or val<best: best=val
            S[T]=best
    return S
def bell(terms,i,j):
    return {T:(1 if (i in T)!=(j in T) else 0) for r in range(1,len(terms)) for T in itertools.combinations(terms,r) if terms[0] in T}
def gen():
    nT=random.randint(2,4); nB=random.randint(1,6); nV=nT+nB
    terms=list(range(nT)); E=[]
    for _ in range(random.randint(1,12)):
        a,b=random.sample(range(nV),2); E.append((a,b))      # parallel edges allowed, terminal-terminal allowed
    if random.random()<.5 and nB>=2:  # duplicate an edge (parallel)
        E.append(random.choice(E))
    cap=[F(random.randint(0,4),random.choice([1,2,3])) for _ in E]
    return nV,terms,E,cap
def useful_paths(nV,terms,E,cap):
    G=[k for k in range(len(E)) if cap[k]>0]
    inc={v:[] for v in range(nV)}
    for k in G: a,b=E[k]; inc[a].append((k,b)); inc[b].append((k,a))
    paths=[]
    def go(start,vs,es):
        v=vs[-1]
        for k,w in inc[v]:
            if w in vs: continue
            if w in terms:
                if w!=start and start<w: paths.append((start,w,es+[k]))
                continue
            go(start,vs+[w],es+[k])
    for t in terms: go(t,[t],[])
    return G,paths
def pockets(nV,terms,E,cap,G):
    bulk=[v for v in range(nV) if v not in terms]; nbr={v:set() for v in range(nV)}
    for k in G: a,b=E[k]; nbr[a].add(b); nbr[b].add(a)
    P=[]
    for r in range(1,len(bulk)+1):
        for D in itertools.combinations(bulk,r):
            D=set(D); out=set().union(*[nbr[v] for v in D])-D
            if len(out)>1: continue
            # connected
            s=[next(iter(D))]; seen=set(s)
            while s:
                v=s.pop()
                for w in nbr[v]:
                    if w in D and w not in seen: seen.add(w); s.append(w)
            if seen==D: P.append((frozenset(D),next(iter(out)) if out else None))
    mx=[(D,z) for D,z in P if not any(D<D2 for D2,_ in P)]
    return mx
bad=0; cnt=0; maxpieces=0
for it in range(int(sys.argv[2]) if len(sys.argv)>2 else 300):
    nV,terms,E,cap=gen(); S=cutfun(nV,terms,E,cap)
    if all(v==0 for v in S.values()): continue
    cnt+=1
    G,paths=useful_paths(nV,terms,E,cap)
    useful=set(k for _,_,es in paths for k in es)
    mx=pockets(nV,terms,E,cap,G)
    # lemma pocket checks
    for (D,z),(D2,z2) in itertools.combinations(mx,2):
        assert not (D&D2) and z not in D2 and z2 not in D, ("pocket",E,cap)
    for k in G:
        if k in useful: continue
        a,b=E[k]; hits=[1 for D,z in mx if {a,b}<=set(D)|({z} if z is not None else set())]
        assert len(hits)==1, ("nonuseful",E,cap,k)
    for D,z in mx:
        for k in G:
            if set(E[k])&D: assert k not in useful
    # construction with random Q_e
    Q={}
    for k in useful:
        Q[k]=random.choice([p for p in paths if k in p[2]])
    N={f:sum(1 for e in useful if e!=f and f in Q[e][2]) for f in useful}
    eps=min(cap[f]/(N[f]+1) for f in useful)/2
    pieces={}
    for e in useful:
        i,j,es=Q[e]; pc=pieces.setdefault((i,j),[F(0)]*len(E))
        for f in es: pc[f]+= (cap[e]-eps*N[e]) if f==e else eps
    for f in range(len(E)): assert sum(p[f] for p in pieces.values())==(cap[f] if f in useful else 0)
    maxpieces=max(maxpieces,len(pieces))
    for fix in pieces:   # try every choice of the absorbing pair
        pcs={k:list(v) for k,v in pieces.items()}
        for f in range(len(E)):
            if f not in useful: pcs[fix][f]+=cap[f]
        for f in range(len(E)): assert sum(p[f] for p in pcs.values())==cap[f]
        for (i,j),c in pcs.items():
            Sp=cutfun(nV,terms,E,c); b=bell(terms,i,j)
            lam=Sp[min((T for T in b if b[T]),key=len)]
            if not (lam>0 and all(Sp[T]==lam*b[T] for T in b)): bad+=1; print("FAIL",E,cap,(i,j),fix)
print("networks",cnt,"bad",bad,"maxpieces",maxpieces)
