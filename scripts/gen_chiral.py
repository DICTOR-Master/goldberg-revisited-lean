#!/usr/bin/env python3
"""Search data for GoldbergRevisited/ChiralPenta.lean (paper #129, Proposition 4: chirality).

Runs, in exact rational arithmetic, the same tests as `Chiral.lean` (polynomial corners in one parameter, the interval
sign test `posI`/`nzI`, the pruned search `chk5`/`chk6` over corner maps keeping the squared distances) and finds, for
each corner, a linear functional (constant or affine in the parameter) largest there alone. Prints the result of each
search to stderr and the Lean data block (`cp…`, `w…`) to stdout. The kernel decides the same tests again in Lean.
Usage: python3 scripts/gen_chiral.py > data.lean
"""
from fractions import Fraction as F
import itertools, sys
def padd(p,q):
    if not p: return list(q)
    if not q: return list(p)
    return [p[0]+q[0]]+padd(p[1:],q[1:])
def psmul(c,p): return [c*x for x in p]
def pmul(p,q):
    if not p: return []
    return padd(psmul(p[0],q),[F(0)]+pmul(p[1:],q))
def psub(p,q): return padd(p,psmul(F(-1),q))
def ppow(p,n):
    r=[F(1)]
    for _ in range(n): r=pmul(p,r)
    return r
def trB(lo,hi,p):
    if not p: return []
    c,rest=p[0],p[1:]
    return padd(psmul(c,ppow([F(1),F(1)],len(rest))),pmul([lo,hi],trB(lo,hi,rest)))
def trI(I,p): return trB(I[1],I[2],p) if I[0]=='bnd' else p
def allPos(q): return all(x>=0 for x in q) and any(x>0 for x in q)
def posI(I,p): return allPos(trI(I,p))
def nzI(I,p): return posI(I,p) or posI(I,psmul(F(-1),p))
def vsub(u,v): return [psub(u[k],v[k]) for k in range(3)]
def qG(G,v):
    r=[]
    for i in range(3):
        for j in range(3): r=padd(r,psmul(G[i][j],pmul(v[i],v[j])))
    return r
def dP(u,v,w):
    return psub(padd(pmul(u[0],psub(pmul(v[1],w[2]),pmul(v[2],w[1]))),pmul(u[2],psub(pmul(v[0],w[1]),pmul(v[1],w[0])))),
                pmul(u[1],psub(pmul(v[0],w[2]),pmul(v[2],w[0]))))
def lw(w,v): return padd(pmul(w[0],v[0]),padd(pmul(w[1],v[1]),pmul(w[2],v[2])))
gE=[[F(1),F(0),F(0)],[F(0),F(1),F(0)],[F(0),F(0),F(1)]]
gH=[[F(1),F(1,2),F(0)],[F(1,2),F(1),F(0)],[F(0),F(0),F(1)]]
def check(I,G,cp):
    n=len(cp)
    d=lambda i,j: qG(G,vsub(cp[i],cp[j]))
    o=lambda a,b,c,e: dP(vsub(cp[b],cp[a]),vsub(cp[c],cp[a]),vsub(cp[e],cp[a]))
    ne=lambda i,j,x,y: nzI(I,psub(d(x,y),d(i,j)))
    if not nzI(I,o(0,1,2,3)): return 'orientation zero'
    R=range(n)
    def rec(pref):
        k=len(pref)
        if k==4 and nzI(I,padd(o(*pref),o(0,1,2,3))): return True
        if k==n: return False
        for x in R:
            if all(not ne(i,k,pref[i],x) for i in range(k)):
                if not rec(pref+[x]): return False
        return True
    return rec([])
def findw(I,cp):
    n=len(cp); W=[]
    cands=sorted(itertools.product(range(-6,7),repeat=3),key=lambda w:(sum(abs(x) for x in w),w))
    cands=[[[F(x)] for x in w] for w in cands]
    comp=[(a,b) for a in range(-3,4) for b in range(-3,4)]
    cands2=[[[F(a),F(b)] for a,b in w] for w in itertools.product(comp,repeat=3)]
    for i in range(n):
        for w in cands+cands2:
            if all(posI(I,psub(lw(w,cp[i]),lw(w,cp[j]))) for j in range(n) if j!=i): W.append(w);break
        else: W.append(None)
    return W
H=F(1,2)
def C(*xs): return [[F(x)] for x in xs]
def T(a,b): return [F(a),F(b)]
pieces={
# name: (interval, gram, corners as PV)
'5I':(('bnd',F(0),F(1)),gE,[C(0,0,0),C(4,0,0),C(1,3,0),C(1,1,3),C(5,1,3),C(2,4,3)]),
'5VI0':(('bnd',F(0),F(1)),gE,[C(-1,0,0),C(-H,H,H),C(-H,-H,H),C(0,0,0),C(H,H,H)]),
'5VIII1':(('bnd',F(0),F(1)),gE,[C(0,0,0),C(0,1,0),C(H,0,1),C(F(7,4),0,0),C(F(9,4),1,0),C(F(7,4),0,1)]),
'5XI':(('bnd',F(0),F(1)),gH,[C(0,0,0),C(0,F(2,3),F(2,3)),C(0,0,F(3,4)),C(1,0,H),C(H,H,F(3,4)),C(F(2,3),0,F(5,6))]),
'5XII':(('bnd',F(0),F(1)),gH,[C(0,0,0),C(1,0,H),C(0,1,1),C(0,0,F(5,2)),C(1,0,F(3,2)),C(0,1,2)]),
'5XIII1':(('bnd',F(0),F(1)),gH,[C(0,0,0),C(1,0,H),C(0,1,1),C(0,0,F(5,4)),C(1,0,F(7,6)),C(0,1,F(4,3))]),
'5XIII0':(('bnd',F(0),F(1)),gH,[C(0,0,0),C(1,0,H),C(0,1,1),C(0,0,F(5,4)),C(1,0,F(3,2))]),
'5XIV1':(('bnd',F(0),F(1)),gH,[C(0,0,0),C(1,0,H),C(0,1,F(3,2)),C(0,0,F(7,3)),C(1,0,F(10,3)),C(0,1,F(11,6))]),
'5XIV0':(('bnd',F(0),F(1)),gH,[C(0,0,0),C(1,0,H),C(0,1,F(3,2)),C(0,0,2),C(1,0,3)]),
'5VI1':(('bnd',F(0),F(1)),gE,[C(-1,0,0),C(-H,H,H),C(-H,-H,H),C(0,0,0),[T(0,H),[H],[H]],[T(0,-H),[-H],[H]]]),
'5IXa':(('bnd',F(0),F(1)),gE,[[[F(-1)],T(1,-1),[F(-1)]],[[F(1)],T(-1,1),[F(-1)]],C(0,0,0),C(-1,-1,-1),C(1,-1,-1)]),
'5IXb':(('bnd',F(1),F(2)),gE,[[[F(-1)],T(1,-1),[F(-1)]],[[F(1)],T(-1,1),[F(-1)]],C(0,0,0),C(-1,-1,-1),C(1,-1,-1)]),
'5X':(('bnd',F(0),F(1)),gE,[[T(1,-1),T(1,1),T(1,-1)],[T(1,1),T(1,-1),T(-1,1)],C(0,0,0),C(0,2,0),C(1,1,-1)]),
'5VIII0':(('pos',),gE,[C(0,0,0),C(0,1,0),[T(0,1),[F(0)],[F(1)]],[T(0,1),[F(0)],[F(0)]],[T(0,2),[F(1)],[F(0)]]]),
}
def lq(x):
    x=F(x)
    return str(x.numerator) if x.denominator==1 else f"{x.numerator}/{x.denominator}"
def lpv(v): return "![" + ", ".join("["+", ".join(lq(c) for c in p)+"]" for p in v) + "]"
res={}
for name,(I,G,cp) in pieces.items():
    r=check(I,G,cp); W=findw(I,cp)
    print(name, 'check', r, 'w', W if None in W else 'ok', file=sys.stderr)
    res[name]=(I,G,cp,W)
out=[]
for name,(I,G,cp,W) in res.items():
    n=len(cp)
    out.append(f"/-- corners of {name} (polynomial coordinates) -/\ndef cp{name} : Fin {n} → PV :=\n  ![" + ",\n    ".join(lpv(v) for v in cp) + "]")
    out.append(f"/-- extremality witnesses of {name} -/\ndef w{name} : Fin {n} → PV :=\n  ![" + ",\n    ".join(lpv(w) for w in W) + "]")
print("\n\n".join(out))
