"""Literal reading of Cui et al. Conj. 2: every network with S != 0 splits (capacities add up) into
<= n(n-1)/2 subnetworks, each realizing a Bell-pair ray. Construction + exact check (Fractions, brute-force cuts)."""
import itertools, random
from fractions import Fraction as F

def cutfun(V, terms, cap):
    bulk=[v for v in V if v not in terms]; S={}
    for r in range(1,len(terms)):
        for T in itertools.combinations(terms,r):
            if terms[0] not in T: continue
            best=None
            for m in range(1<<len(bulk)):
                U=set(T)|{bulk[i] for i in range(len(bulk)) if m>>i&1}
                val=sum(c for (a,b),c in cap.items() if (a in U)!=(b in U))
                best=val if best is None or val<best else best
            S[T]=best
    return S

def simple_paths(adj, terms, a):
    out=[]
    def go(path):
        v=path[-1]
        for w in adj[v]:
            if w in path: continue
            if w in terms:
                if w!=a: out.append(path+[w])
                continue
            go(path+[w])
    go([a]); return out

def decompose(V, terms, cap):
    E=[e for e,c in cap.items() if c>0]
    adj={v:set() for v in V}
    for a,b in E: adj[a].add(b); adj[b].add(a)
    paths=[p for a in terms for p in simple_paths(adj,terms,a) if p[0]<p[-1]]
    key=lambda a,b: tuple(sorted((a,b)))
    Q={}
    for p in paths:
        for e in zip(p,p[1:]):
            Q.setdefault(key(*e),p)
    useful=set(Q); N={f:sum(1 for e,p in Q.items() if e!=f and f in {key(*x) for x in zip(p,p[1:])}) for f in useful}
    eps=min(F(cap[f])/(N[f]+1) for f in useful)/2 if useful else None
    pieces={}
    for e,p in Q.items():
        pair=(p[0],p[-1]); pc=pieces.setdefault(pair,{})
        for x in zip(p,p[1:]):
            f=key(*x); pc[f]=pc.get(f,0)+(F(cap[f])-eps*N[f] if f==e else eps)
    nonuseful=[e for e in E if e not in useful]
    if pieces:
        first=next(iter(pieces))
        for e in nonuseful: pieces[first][e]=pieces[first].get(e,0)+F(cap[e])
    return pieces, nonuseful

def check(V, terms, cap, label):
    pieces, nonuseful = decompose(V, terms, cap)
    S=cutfun(V,terms,cap)
    if not pieces:
        print(f"{label}: no useful edge, S==0: {all(v==0 for v in S.values())}"); return
    tot={}
    for pc in pieces.values():
        for e,c in pc.items(): tot[e]=tot.get(e,0)+c
    assert all(tot.get(e,0)==F(c) for e,c in cap.items() if c>0) and set(tot)<={e for e,c in cap.items() if c>0}, "capacities"
    for (a,b),pc in pieces.items():
        full={e:pc.get(e,0) for e in cap}
        Sp=cutfun(V,terms,full); lam=None
        for T,v in Sp.items():
            sep=(a in T)!=(b in T)
            if sep:
                lam=v if lam is None else lam; assert v==lam>0, (label,a,b,T,v)
            else: assert v==0, (label,a,b,T,v)
    print(f"{label}: OK, {len(pieces)} Bell pieces (pairs {sorted(pieces)}), {len(nonuseful)} pendant edges absorbed")

# H9(1)
A=["05","06","15","17","26","27"];B=["45","46","47"];D=["85","86","87"];P=["38"]
cap={(int(e[0]),int(e[1])) if e[0]<e[1] else (int(e[1]),int(e[0])):1 for e in A+B+D+P}
check(list(range(9)),[0,1,2,3,4],cap,"H9(1)")
# H9(1) plus pendant junk and a terminal-free component
cap2=dict(cap); cap2.update({(5,9):2,(9,10):3,(5,10):1,(3,11):4,(11,12):1,(13,14):5})
check(list(range(15)),[0,1,2,3,4],cap2,"H9(1)+pendants")
# random graphs
random.seed(1); bad=0
for trial in range(300):
    nv=random.randint(4,9); n=random.randint(2,min(5,nv)); terms=list(range(n)); V=list(range(nv))
    cap={}
    for a,b in itertools.combinations(V,2):
        if random.random()<0.35: cap[(a,b)]=random.randint(1,5)
    if not cap: continue
    try: check(V,terms,cap,f"rand{trial}") if trial%60==0 else (lambda: None)()
    except AssertionError as ex: print("FAIL",trial,ex); bad+=1
    if trial%60: 
        try:
            pieces,_=decompose(V,terms,cap)
            if pieces:
                S=cutfun(V,terms,cap)
                for (a,b),pc in pieces.items():
                    Sp=cutfun(V,terms,{e:pc.get(e,0) for e in cap})
                    vals=[v for T,v in Sp.items() if (a in T)!=(b in T)]
                    assert len(set(vals))==1 and vals[0]>0 and all(v==0 for T,v in Sp.items() if (a in T)==(b in T))
        except AssertionError: print("FAIL",trial); bad+=1
print("random failures:",bad)
