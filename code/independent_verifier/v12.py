import sys,itertools; sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from graphs import *
from collections import deque
out=[]
def P(*a):
    s=" ".join(str(x) for x in a); print(s); out.append(s)
# ---------- ITEM 1: G9 ----------
g=G9(); S=g.cutvals()
P("G9 entropies (mask->S):",{T:str(S[T]) for T in Tmasks(4)})
Sfull=lambda T: S[T] if not (T>>3)&1 else S[15^T]
sing=[Sfull(1<<i) for i in range(4)]
pairs=[Sfull(T) for T in (3,5,9,6,10,12)]
P("S(i)=",[str(x) for x in sing]," S(ij) all six=",[str(x) for x in pairs])
I3=sum(sing)-Sfull(3)-Sfull(5)-Sfull(9)
P("I3=",I3," w_r=",-I3/2, " all pairwise MI zero:",all(Sfull(1<<i)+Sfull(1<<j)-Sfull((1<<i)|(1<<j))==0 for i in range(4) for j in range(i+1,4)))
# spider enumeration
edges=[(u,v) for u,v,_ in g.edges]; eid={frozenset(e):i for i,e in enumerate(edges)}
adj={v:[] for v in range(9)}
for u,v in edges: adj[u].append(v); adj[v].append(u)
def paths(s,t):
    res=[]
    def dfs(x,vis,mask):
        if x==t: res.append(mask); return
        for y in adj[x]:
            if y in vis: continue
            dfs(y,vis|{y},mask|(1<<eid[frozenset((x,y))]))
    dfs(s,{s},0); return res
spiders=set(); 
for v in [4,5,6,7,8]:
    pl=[paths(v,t) for t in range(4)]
    def rec(i,mask):
        if i==4: spiders.add(mask); return
        for m in pl[i]:
            if m&mask==0: rec(i+1,mask|m)
    rec(0,0)
spiders=sorted(spiders); P("distinct edge-disjoint 4-spider edge-sets:",len(spiders))
# LP upper bound
Aub=np.zeros((16,len(spiders)))
for j,m in enumerate(spiders):
    for e in range(16):
        if (m>>e)&1: Aub[e,j]=1
res=linprog(-np.ones(len(spiders)),A_ub=Aub,b_ub=np.ones(16),bounds=[(0,None)]*len(spiders),method="highs")
P("spider-packing LP optimum (float):",-res.fun)
# exact dual cert: y=1/2 on hub edges
y=[F(0)]*16
for e in HUB: y[eid[frozenset(e)]]=F(1,2)
ok=all(sum(y[e] for e in range(16) if (m>>e)&1)>=1 for m in spiders)
P("exact dual cert (y=1/2 on 4 hub edges, sum=",sum(y),") covers all spiders:",ok)
# 12-spider witness exact
Bv=[4,5,6,7]; tv={4:3,5:2,6:1,7:0}
load=[F(0)]*16; cnt=0
for v in Bv:
    for u in Bv:
        if u==v: continue
        legs=[(v,a) for a in range(4) if a!=tv[v]]+[(v,8),(8,u),(u,tv[v])]
        # validity: edges exist, distinct
        ids=[eid[frozenset(e)] for e in legs]; assert len(set(ids))==6
        # legs reach distinct terminals
        for i in ids: load[i]+=F(1,6)
        cnt+=1
P("witness spiders:",cnt," total weight",cnt*F(1,6)," max edge load",max(load)," hub loads",[str(load[eid[frozenset(e)]]) for e in HUB]," cube loads set",sorted(set(str(load[eid[frozenset(e)]]) for e in CUBE)))
# walk packing LP
arcs=[(u,v) for u,v in edges]+[(v,u) for u,v in edges]
cent=[4,5,6,7,8]; nc=len(cent); na=len(arcs)
nv=nc+nc*4*na
def fi(c,t,a): return nc+(c*4+t)*na+a
Aeq=[];beq=[]
for c,v in enumerate(cent):
    for t in range(4):
        for x in range(9):
            row=np.zeros(nv)
            for a,(p,q) in enumerate(arcs):
                if p==x: row[fi(c,t,a)]+=1
                if q==x: row[fi(c,t,a)]-=1
            # net outflow: lam at v, -lam at t
            if x==v: row[c]-=1
            if x==t: row[c]+=1
            Aeq.append(row);beq.append(0)
Aub=np.zeros((16,nv))
for e in range(16):
    for c in range(nc):
        for t in range(4):
            for a,(p,q) in enumerate(arcs):
                if frozenset((p,q))==frozenset(edges[e]): Aub[e,fi(c,t,a)]=1
res=linprog(np.concatenate([-np.ones(nc),np.zeros(nv-nc)]),A_ub=Aub,b_ub=np.ones(16),A_eq=np.array(Aeq),b_eq=beq,bounds=[(0,None)]*nv,method="highs")
P("walk-packing LP optimum (float):",-res.fun," 8/3=",8/3, " lambda:",np.round(res.x[:nc],4))
# exact: distances
def bfs(s):
    d={s:0};q=deque([s])
    while q:
        x=q.popleft()
        for y in adj[x]:
            if y not in d: d[y]=d[x]+1;q.append(y)
    return d
tot={v:sum(bfs(v)[t] for t in range(4)) for v in cent}
P("min total walk length from each center:",tot,"-> dual y=1/6 on all 16 edges gives bound 16/6 =",F(16,6))
# exact witness loads
load={i:F(0) for i in range(16)}
lam=F(2,3); cons_ok=True
def add(path,w):
    for x,y2 in zip(path,path[1:]): load[eid[frozenset((x,y2))]]+=w
for v in Bv:
    for a in range(4):
        if a!=tv[v]: add([v,a],lam)
    t=tv[v]; tot_flow=F(0)
    for u in Bv:
        if u==v: continue
        add([v,8,u,t],F(1,6)); tot_flow+=F(1,6)
        for a in range(4):
            if frozenset((v,a)) in eid and frozenset((u,a)) in eid:
                add([v,a,u,t],F(1,36)); tot_flow+=F(1,36)
    P(" center",v,"flow to opposite terminal",t,"=",tot_flow,"(need 2/3)")
P("walk witness: total weight",4*lam,"max load",max(load.values()),"min load",min(load.values()),"all loads==1:",all(l==1 for l in load.values()))
open("out_item1.txt","w").write("\n".join(out))
