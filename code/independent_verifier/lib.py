# Independent verifier library (written from scratch). Exact Fractions + HiGHS LP.
from fractions import Fraction as F
import itertools, numpy as np
from scipy.optimize import linprog
from scipy import sparse

class Net:
    def __init__(self, nv, edges, terms):
        # edges: list of (u,v,cap Fraction); terms: ordered list of terminal vertex ids
        self.nv=nv; self.edges=[(u,v,F(c)) for u,v,c in edges]; self.terms=list(terms)
        self.n=len(terms)
    def cutvals(self, caps=None):
        """exact min cut S[T] for T mask over terminals (T not containing last terminal)."""
        caps = caps if caps is not None else [e[2] for e in self.edges]
        n=self.n; best={}
        tid={t:i for i,t in enumerate(self.terms)}
        last=self.terms[-1]
        for U in range(1<<self.nv):
            if (U>>last)&1: continue
            T=0
            for t,i in tid.items():
                if (U>>t)&1: T|=1<<i
            c=F(0)
            for (u,v,_),cap in zip(self.edges,caps):
                if ((U>>u)&1)!=((U>>v)&1): c+=cap
            if T not in best or c<best[T]: best[T]=c
        return best  # keys all masks 0..2^(n-1)-1 (0 -> 0)

def Tmasks(n): return list(range(1,1<<(n-1)))
def fmt(x): return str(x)

# --- cut matrix for LP (floats) ---
def cut_matrix(net):
    n=net.n; last=net.terms[-1]; tid={t:i for i,t in enumerate(net.terms)}
    Us=[];Ts=[]
    for U in range(1<<net.nv):
        if (U>>last)&1: continue
        T=0
        for t,i in tid.items():
            if (U>>t)&1: T|=1<<i
        Us.append(U);Ts.append(T)
    Us=np.array(Us);Ts=np.array(Ts)
    M=np.zeros((len(Us),len(net.edges)))
    for j,(u,v,_) in enumerate(net.edges):
        M[:,j]=(((Us>>u)&1)!=((Us>>v)&1))
    return Us,Ts,M

# --- rays of 5-terminal (pure) cone ---
def ray_vectors5():
    n=5; rays={}
    def val(fn): return {T:F(fn(T)) for T in Tmasks(n)}
    def inT(T,i): return (T>>i)&1
    for i,j in itertools.combinations(range(5),2):
        rays[f"Bell{i}{j}"]=val(lambda T,i=i,j=j: 1 if inT(T,i)!=inT(T,j) else 0)
    for e in range(5):
        S=[i for i in range(5) if i!=e]
        rays[f"PT4(omit{e})"]=val(lambda T,S=S: min(sum(inT(T,i) for i in S),4-sum(inT(T,i) for i in S)))
    for h in range(5):
        w=[2 if i==h else 1 for i in range(5)]
        rays[f"Star2(heavy{h})"]=val(lambda T,w=w: min(sum(w[i] for i in range(5) if inT(T,i)), 6-sum(w[i] for i in range(5) if inT(T,i))))
    return rays

# --- LP: min uniform blowup t for decomposition into the given rays ---
def min_blowup(net, rays, tol=1e-9, verbose=False, S=None):
    names=list(rays); R=len(names); E=len(net.edges); n=net.n
    Ts=Tmasks(n)
    if S is None: S=net.cutvals()
    Us,UT,M=cut_matrix(net)
    capv=np.array([float(e[2]) for e in net.edges])
    nvar=R+R*E+1
    ci=lambda r,e: R+r*E+e
    tvar=nvar-1
    # equalities
    Aeq=np.zeros((len(Ts),nvar)); beq=np.zeros(len(Ts))
    for a,T in enumerate(Ts):
        for r,nm in enumerate(names): Aeq[a,r]=float(rays[nm][T])
        beq[a]=float(S[T])
    # capacity rows
    Acap=np.zeros((E,nvar)); bcap=capv.copy()
    for e in range(E):
        for r in range(R): Acap[e,ci(r,e)]=1
        Acap[e,tvar]=-capv[e]
    rows=[];cut_set=set()
    cobj=np.zeros(nvar);cobj[tvar]=1
    for it in range(200):
        if rows:
            Ac=np.array([x[0] for x in rows]);bc=np.zeros(len(rows))
            A=np.vstack([Acap,Ac]);b=np.concatenate([bcap,bc])
        else: A=Acap;b=bcap
        res=linprog(cobj,A_ub=A,b_ub=b,A_eq=Aeq,b_eq=beq,bounds=[(0,None)]*nvar,method="highs")
        if res.status!=0: return None
        x=res.x; added=0
        for r,nm in enumerate(names):
            c=x[R+r*E:R+(r+1)*E]; lam=x[r]
            cuts=M@c
            for T in Ts:
                v=float(rays[nm][T])*lam
                if v<=tol: continue
                idx=np.where(UT==T)[0]
                k=idx[np.argmin(cuts[idx])]
                if cuts[k]<v-tol and (r,k) not in cut_set:
                    cut_set.add((r,k))
                    row=np.zeros(nvar);row[r]=float(rays[nm][T]);
                    row[R+r*E:R+(r+1)*E]=-M[k]
                    rows.append((row,));added+=1
        if verbose: print("iter",it,"t=",res.x[tvar],"rows",len(rows),"added",added)
        if added==0: break
    x=res.x
    lam={names[r]:x[r] for r in range(R)}
    caps={names[r]:x[R+r*E:R+(r+1)*E] for r in range(R)}
    return x[tvar],lam,caps

def rationalize_check(net, rays, t, lam, caps, S=None, den=10**4):
    """exact check of rounded decomposition with blowup t (Fraction). returns (ok, report)"""
    if S is None: S=net.cutvals()
    n=net.n; Ts=Tmasks(n)
    lamF={k:F(float(v)).limit_denominator(den) for k,v in lam.items() if v>1e-9}
    capF={k:[F(float(x)).limit_denominator(den) for x in caps[k]] for k in lamF}
    ok=True; msgs=[]
    for T in Ts:
        s=sum(lamF[k]*rays[k][T] for k in lamF)
        if s!=S[T]: ok=False; msgs.append(f"sum mismatch T={T}")
    for e,(u,v,c) in enumerate(net.edges):
        if sum(capF[k][e] for k in lamF) > (1+t)*c: ok=False; msgs.append(f"cap exceeded edge {u}-{v}")
    for k in lamF:
        cv=net.cutvals(capF[k])
        for T in Ts:
            if cv[T] < lamF[k]*rays[k][T]: ok=False; msgs.append(f"{k} cut T={T} {cv[T]}<{lamF[k]*rays[k][T]}"); break
    return ok,lamF,capF,msgs
