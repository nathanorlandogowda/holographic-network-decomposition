"""Parse every path certificate printed in paper_v4.tex and check loads and values exactly. python -I check_tex_certs.py <tex>"""
import re, sys
from fractions import Fraction as F
s = open(sys.argv[1], encoding='utf-8').read()
cls = {**{e:'A' for e in ["05","06","15","17","26","27"]}, **{e:'B' for e in ["45","46","47"]},
       **{e:'D' for e in ["58","68","78"]}, '38':'P'}
def key(u,v): return "".join(sorted((u,v)))
def parse(txt):
    out=[]
    for p,m in re.findall(r'((?:\$\d\$-)+\$\d\$) \((\d+)\)', txt):
        out.append((re.findall(r'\$(\d)\$',p), int(m)))
    return out
def check(paths, caps, side, value, label):
    load={}
    for vs,m in paths:
        assert vs[0] in side and vs[-1] not in side, (label, vs)
        assert all(v not in "01234" for v in vs[1:-1]), (label, "passes terminal", vs)
        for a,b in zip(vs,vs[1:]):
            k=key(a,b); assert k in cls, (label,k); load[k]=load.get(k,0)+m
    over=[k for k,l in load.items() if l>caps[cls[k]]]
    tot=sum(m for _,m in paths)
    print("%-28s value %3d (need %3d)  overloaded: %s" % (label, tot, value, over or "none"))
    assert not over and tot==value
tab = s[s.index(r"\label{tab:cert}"):s.index(r"\end{table}")]
top, bot = tab.split(r"\midrule")[1], tab.split(r"\midrule")[2]
c1={'A':3,'B':2,'D':4,'P':0}; c2={'A':3,'B':4,'D':4,'P':6}
for part,caps in ((top,c1),(bot,c2)):
    for row in part.strip().split(r"\\"):
        if '&' not in row: continue
        lab,val,txt = [x.strip() for x in row.split('&')]
        first = re.findall(r'\$([0-9]+)\\,\|\\,([0-9]+)\$', lab)[0]
        if txt.startswith('(none'): print(lab[:28], "value 0"); continue
        check(parse(txt), caps, set(first[0]), int(val), ("c1 " if caps is c1 else "c2 ")+first[0]+"|"+first[1])
rq = s[s.index(r"\label{rem:quant}"):s.index(r"(ii) Deleting")]
w={'A':7,'B':5,'D':5,'P':0}
seg = rq[rq.index("for $\\{0,1\\}"):rq.index("certify it")]
check(parse(seg), w, {'0','1'}, 24, "12c1 01|24 (Remark)")
