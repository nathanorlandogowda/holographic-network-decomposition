from fractions import Fraction as F
import sys; sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from lib import *
A=[(0,5),(0,6),(1,5),(1,7),(2,6),(2,7)]
B=[(4,5),(4,6),(4,7)]
D=[(8,5),(8,6),(8,7)]
P=[(3,8)]
def H9(d=F(1)):
    d=F(d)
    ed=[(u,v,1) for u,v in A+B]+[(u,v,d) for u,v in D]+[(u,v,1) for u,v in P]
    return Net(9,ed,[0,1,2,3,4])
def H9_edges_idx(): return {'A':list(range(0,6)),'B':list(range(6,9)),'D':list(range(9,12)),'P':[12]}
CUBE=[(0,4),(0,5),(0,6),(1,4),(1,5),(1,7),(2,4),(2,6),(2,7),(3,5),(3,6),(3,7)]
HUB=[(4,8),(5,8),(6,8),(7,8)]
def G9(): return Net(9,[(u,v,1) for u,v in CUBE+HUB],[0,1,2,3])
def G9_5(): return Net(9,[(u,v,1) for u,v in CUBE+HUB],[0,1,2,3,4])
def G10(): return Net(10,[(u,v,1) for u,v in CUBE+HUB]+[(4,9,1)],[0,1,2,3,9])
def pendant_norm(net, cap=None):
    """attach each terminal t to new boundary vertex t' by edge cap (default weighted degree of t); t becomes bulk"""
    deg={t:sum(c for u,v,c in net.edges if u==t or v==t) for t in net.terms}
    nv=net.nv; ed=list(net.edges); newt=[]
    for t in net.terms:
        ed.append((t,nv,deg[t] if cap is None else F(cap))); newt.append(nv); nv+=1
    return Net(nv,ed,newt)
def Hn4(n):
    # H_{n+4}: H9(1) + pendant boundary vertices A5.. attached to terminal 3
    base=H9(1); ed=list(base.edges); nv=9; terms=[0,1,2,3,4]
    for k in range(5,n):
        ed.append((3,nv,1)); terms.append(nv); nv+=1
    return Net(nv,ed,terms)
