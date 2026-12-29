#!/usr/bin/env python3
"""Region certificates for Goldberg's counts n and p (paper #129, Table 4, "Region checked").

For each entry where Goldberg names the region that his n (or p) copies fill, the study's certificate gives the copies
inside the region. Here each copy is written as a rational motion (keeping the Gram form of the frame) of the row's
corners, the region by a corner and three edges, with separating normals and a tetrahedral split of the piece.
Needs the study script pentahedra.py (vendored next to this script). Writes RegionCerts.body.txt (the body of
GoldbergRevisited/RegionCerts.lean after its header) and regions.lean.txt (the list in Statement and Challenge). Prints FINAL ok when all
fifteen certificates pass the same checks in Python as the Lean `RCert.check`.
"""
import sys, os, itertools
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pentahedra as P
import sympy as sp

R = sp.Rational
# sym, row name, Lean piece term, construction (rep), study cert (rep), hex, count
ENTRIES = [
    ('5-I', 'row5I', 'goldberg5I 4 1 3 1 1 3', lambda: P.c_5I(4, 1, 3, 1, 1, 3), None, False, 2),
    ('5-II-1', 'row5II1', 'goldberg5II1 2 1 (1 / 4) (3 / 2)', lambda: P.c_5II(2, 1, R(1, 4), R(3, 2)),
     lambda: P.cert_5II((2, 1, R(1, 4), R(3, 2))), False, 4),
    ('5-II-0', 'row5II0', 'goldberg5II0 2 1 (1 / 4)', lambda: P.c_5II(2, 1, R(1, 4), R(1, 2)),
     lambda: P.cert_5II((2, 1, R(1, 4), R(1, 2))), False, 4),
    ('5-III', 'row5III', 'goldberg5III 3 1', lambda: P.c_5III(3, 1), lambda: P.cert_5III((3, 1)), False, 6),
    ('5-IV', 'row5IV', 'goldberg5IV 3 1', lambda: P.c_5IV(3, 1), lambda: P.cert_5IV((3, 1)), False, 3),
    ('5-VIII-1', 'row5VIII1', 'goldberg5VIII1 1 (1 / 2) 4', lambda: P.c_5VIII(1, R(1, 2), 4),
     lambda: P.cert_5VIII((1, R(1, 2), 4)), False, 8),
    ('5-VIII-0', 'row5VIII0', 'goldberg5VIII0 1 (1 / 2)', lambda: P.c_5VIII(1, R(1, 2), R(3, 2)),
     lambda: P.cert_5VIII((1, R(1, 2), R(3, 2))), False, 8),
    ('5-IX', 'row5IX', 'goldberg5IX (1 / 2)', lambda: P.c_5IX(R(1, 2)), lambda: P.cert_5IX((R(1, 2),)), False, 12),
    ('5-X', 'row5X', 'goldberg5X (1 / 4)', lambda: P.c_5X(R(1, 4)), lambda: P.cert_5X((R(1, 4),)), False, 6),
    ('5-XI', 'row5XI', 'goldberg5XI (1 / 2) (1 / 3)', lambda: P.c_5XI(R(1, 2), R(1, 3)),
     lambda: P.cert_5XI((R(1, 2), R(1, 3))), True, 6),
    ('5-XII', 'row5XII', 'goldberg5XII (1 / 2) 1', lambda: P.c_5XII(R(1, 2), 1), lambda: P.cert_5XII((R(1, 2), 1)),
     True, 3),
    ('5-XIII-1', 'row5XIII1', 'goldberg5XIII1 (1 / 2) 1 (1 / 3)', lambda: P.c_5XIII(R(1, 2), 1, R(1, 3)),
     lambda: P.cert_5XIII((R(1, 2), 1, R(1, 3))), True, 6),
    ('5-XIII-0', 'row5XIII0', 'goldberg5XIII0 (1 / 2) 1', lambda: P.c_5XIII(R(1, 2), 1, 0),
     lambda: P.cert_5XIII((R(1, 2), 1, 0)), True, 6),
    ('5-XIV-1', 'row5XIV1', 'goldberg5XIV1 (1 / 2) 1 (1 / 3)', lambda: P.c_5XIV(R(1, 2), 1, R(1, 3)),
     lambda: P.cert_5XIV((R(1, 2), 1, R(1, 3))), True, 3),
    ('5-XIV-0', 'row5XIV0', 'goldberg5XIV0 (1 / 2) 1', lambda: P.c_5XIV(R(1, 2), 1, 0),
     lambda: P.cert_5XIV((R(1, 2), 1, 0)), True, 3),
]
E9 = 'ABCDEF'

def F(x): return Fr(str(x))
def V(p): return tuple(F(x) for x in p)
def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def add(a, b): return tuple(x + y for x, y in zip(a, b))
def sc(k, a): return tuple(k * x for x in a)
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def cross(u, v): return (u[1]*v[2] - u[2]*v[1], u[2]*v[0] - u[0]*v[2], u[0]*v[1] - u[1]*v[0])
def det3(u, v, w): return dot(u, cross(v, w))
def gram(hex_, u, v):
    if hex_: return u[0]*v[0] + (u[0]*v[1] + u[1]*v[0]) / 2 + u[1]*v[1] + u[2]*v[2]
    return u[0]*v[0] + u[1]*v[1] + u[2]*v[2]
def matmul(A, B): return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
def inv3(M):
    a = M; d = (a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1]) - a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])
                + a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]))
    C = [[(a[(j+1)%3][(i+1)%3]*a[(j+2)%3][(i+2)%3] - a[(j+1)%3][(i+2)%3]*a[(j+2)%3][(i+1)%3]) / d for j in range(3)]
         for i in range(3)]
    return C
def apply(A, t, p): return tuple(sum(A[i][j] * p[j] for j in range(3)) + t[i] for i in range(3))

def q(x):
    x = F(x)
    if x.denominator == 1: return str(x.numerator) if x >= 0 else '(%d)' % x.numerator
    return '(%d / %d)' % (x.numerator, x.denominator)
def vec(v): return '![%s]' % ', '.join(q(x) for x in v)
def mat(A): return '![%s]' % ', '.join(vec(r) for r in A)
def prim(n):
    """scale a rational normal to a primitive integer vector"""
    import math
    den = 1
    for x in n: den = den * x.denominator // math.gcd(den, x.denominator)
    m = [int(x * den) for x in n]
    g = 0
    for x in m: g = math.gcd(g, abs(x))
    return tuple(Fr(x // g) for x in m)

def euclid(hex_, v):
    """the !₂ literal of framePt hex v"""
    if not hex_: return '!₂[%s]' % ', '.join(lit(x) for x in v)
    x = v[0] + v[1] / 2; y = v[1] / 2
    if y == 0: ys = '0'
    elif y == 1: ys = '√3'
    elif y == -1: ys = '-√3'
    else:
        ys = ('%d * √3' % y.numerator if y.denominator == 1 else
              ('√3 / %d' % y.denominator if y.numerator == 1 else
               ('-√3 / %d' % y.denominator if y.numerator == -1 else '%d * √3 / %d' % (y.numerator, y.denominator))))
    return '!₂[%s, %s, %s]' % (lit(x), ys, lit(v[2]))
def lit(x):
    x = F(x)
    if x.denominator == 1: return str(x.numerator)
    return ('%d / %d' % (x.numerator, x.denominator)) if x > 0 else ('-(%d / %d)' % (-x.numerator, x.denominator))

def motion(hex_, ref, Q):
    """a rational motion A x + t with AᵀGA = G taking the corner set ref onto the point set Q"""
    G = lambda a, b: gram(hex_, sub(a, b), sub(a, b))
    n = len(ref)
    base = None
    for quad in itertools.combinations(range(n), 4):
        if det3(*[sub(ref[quad[k]], ref[quad[0]]) for k in (1, 2, 3)]) != 0: base = quad; break
    sols = []
    def bt(f):
        i = len(f)
        if i == n: sols.append(list(f)); return
        for j in range(n):
            if j not in f and all(G(ref[i], ref[k]) == G(Q[j], Q[f[k]]) for k in range(i)): bt(f + [j])
    bt([])
    for f in sols:
        Pm = [[sub(ref[base[k]], ref[base[0]])[i] for k in (1, 2, 3)] for i in range(3)]
        Qm = [[sub(Q[f[base[k]]], Q[f[base[0]]])[i] for k in (1, 2, 3)] for i in range(3)]
        A = matmul(Qm, inv3(Pm))
        t = sub(Q[f[base[0]]], apply(A, (0, 0, 0), ref[base[0]]))
        if all(apply(A, t, ref[i]) == Q[f[i]] for i in range(n)):
            cols = [tuple(A[i][j] for i in range(3)) for j in range(3)]
            e = [tuple(Fr(1) if i == j else Fr(0) for i in range(3)) for j in range(3)]
            if all(gram(hex_, cols[j], cols[k]) == gram(hex_, e[j], e[k]) for j in range(3) for k in range(3)):
                return A, t
    raise ValueError('no motion')

def region_of(pts):
    pts = [V(p) for p in pts]; pts = list(dict.fromkeys(pts))
    S = set(pts)
    if len(pts) == 8:
        for o in pts:
            ds = [sub(p, o) for p in pts if p != o]
            for u, v, w in itertools.combinations(ds, 3):
                cand = {add(o, add(add(sc(a, u), sc(b, v)), sc(c, w))) for a in (0, 1) for b in (0, 1) for c in (0, 1)}
                if cand == S and det3(u, v, w) != 0:
                    if det3(u, v, w) < 0: u, v = v, u
                    return True, o, (u, v, w)
    if len(pts) == 6:
        for o in pts:
            ds = [sub(p, o) for p in pts if p != o]
            for w in ds:
                for u, v in itertools.combinations(ds, 2):
                    cand = {o, add(o, u), add(o, v), add(o, w), add(add(o, u), w), add(add(o, v), w)}
                    if cand == S and det3(u, v, w) != 0:
                        if det3(u, v, w) < 0: u, v = v, u
                        return False, o, (u, v, w)
    raise ValueError('region not recognised')

def hiLo(n, U): return max(dot(n, p) for p in U), min(dot(n, p) for p in U)
def sepN(n, U, W):
    hu, lu = hiLo(n, U); hw, lw = hiLo(n, W)
    return hu <= lw or hw <= lu
def candidates(U, W):
    PU, PW = P.Piece(list(U)), P.Piece(list(W))
    axes = list(PU.normals) + list(PW.normals)
    for e1 in PU.edirs:
        for e2 in PW.edirs:
            ax = cross(e1, e2)
            if ax != (0, 0, 0): axes.append(ax)
    return [V(a) for a in axes]
def find_sep(normals, U, W):
    for n in normals:
        if sepN(n, U, W): return
    for a in candidates(U, W):
        if sepN(a, U, W):
            normals.append(prim(a)); return
    raise ValueError('not separated')

def tetvol(a, b, d, e): return abs(det3(sub(b, a), sub(d, b), sub(e, d))) / 6

lib = []; reg = []; names = []; ok = True
for sym, rn, piece, cons, certf, hex_, count in ENTRIES:
    L = cons()
    G = P.GOLD[sym]
    labels = E9 if G['edges'] == P.E9 else 'ABCDE'
    corners = [V(L[c]) for c in labels]
    uniq = list(dict.fromkeys(corners))
    if certf is None:      # 5-I: the prism and its point reflection fill the parallelepiped (study, extra_cert)
        cert = P.cert_5I((4, 1, 3, 1, 1, 3))
        ec = cert['extra_cert']
        copies = [[V(p) for p in qq.pts] for qq in ec['pieces']]
        cpts = ec['container']
    else:
        cert = certf()
        (name, cpts, idx, expect), = cert['containers']
        assert expect == count and len(idx) == count, (sym, expect, idx)
        copies = [[V(p) for p in cert['pieces'][k].pts] for k in idx]
    par, o, (u, v, w) = region_of(cpts)
    D = det3(u, v, w)
    mots = [motion(hex_, uniq, Qc) for Qc in copies]
    copyL = [[apply(A, t, c) for c in corners] for (A, t) in mots]
    # inside
    duals = [cross(v, w), cross(w, u), cross(u, v)]
    def crd(z): return [dot(duals[r], z) - dot(duals[r], o) for r in range(3)]
    for cl in copyL:
        for z in cl:
            a = crd(z)
            good = 0 <= a[0] and 0 <= a[1] and 0 <= a[2] <= D and ((a[0] <= D and a[1] <= D) if par else a[0] + a[1] <= D)
            if not good: ok = False; print('OUTSIDE', sym, z)
    # tets on the corners (indices into the row corners): a split of the piece
    idxu = [corners.index(c) for c in uniq]
    vol = P.Piece(uniq).vol
    tets = None
    cands = [t for t in itertools.combinations(idxu, 4) if tetvol(*[corners[i] for i in t]) > 0]
    for k in range(1, 5):
        for combo in itertools.combinations(cands, k):
            if sum(tetvol(*[corners[i] for i in t]) for t in combo) != vol: continue
            tl = [[corners[i] for i in t] for t in combo]
            if all(any(sepN(a, tl[x], tl[y]) for a in candidates(tl[x], tl[y]))
                   for x, y in itertools.combinations(range(k), 2)):
                tets = combo; break
        if tets: break
    assert tets, sym
    normals = []
    for i, j in itertools.combinations(range(len(copyL)), 2):
        find_sep(normals, copyL[i], copyL[j])
    for cl in copyL:
        tl = [[cl[i] for i in t] for t in tets]
        for x, y in itertools.combinations(range(len(tets)), 2):
            find_sep(normals, tl[x], tl[y])
    volQ = sum(tetvol(*[cl[i] for i in t]) for cl in copyL for t in tets)
    want = D if par else D / 2
    if volQ != want: ok = False; print('VOLUME', sym, volQ, want)
    cn = 'rc' + rn[3:]
    names.append((sym, cn, rn, piece, count, par, hex_, o, (u, v, w)))
    region = ('parReg %s %s %s %s' % (euclid(hex_, o), euclid(hex_, u), euclid(hex_, v), euclid(hex_, w))
              if par else 'triPrism %s %s %s %s' % (euclid(hex_, o), euclid(hex_, u), euclid(hex_, v), euclid(hex_, w)))
    reg.append('("%s", %s, %d,\n    %s)' % (sym, piece, count, region))
    mt = ',\n    '.join('⟨%s, %s⟩' % (mat(A), vec(t)) for A, t in mots)
    lib.append(
        '/-- %s: %d copies fill the %s -/\ndef %s : RCert where\n  hex := %s\n  corners := %s.corners\n'
        '  mots := [%s]\n  par := %s\n  o := %s\n  b := ![%s, %s, %s]\n  normals := [%s]\n  tets := [%s]\n\n'
        'theorem %s_check : %s.check = true := by decide +kernel\n\n'
        'theorem %s_region : FilledBy (%s) %d (%s) := by\n'
        '  refine %s.filledBy %s_check %s_link ?_\n'
        '  rw [%s.region_%s %s_check rfl]\n'
        '  show %s = _\n'
        '  have e0 : framePt %s %s = %s := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf\n'
        '  have e1 : framePt %s %s = %s := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf\n'
        '  have e2 : framePt %s %s = %s := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf\n'
        '  have e3 : framePt %s %s = %s := by ext i; fin_cases i <;> simp [framePt] <;> ring_nf\n'
        '  rw [e0, e1, e2, e3]'
        % (sym, count, 'parallelepiped' if par else 'triangular prism', cn, 'true' if hex_ else 'false', rn, mt,
           'true' if par else 'false', vec(o), vec(u), vec(v), vec(w), ', '.join(vec(n) for n in normals),
           ', '.join('(%d, %d, %d, %d)' % t for t in tets),
           cn, cn, cn, piece, count, region, cn, cn, rn, cn, 'true' if par else 'false', cn,
           ('parReg (framePt %s %s) (framePt %s %s) (framePt %s %s) (framePt %s %s)' if par else
            'triPrism (framePt %s %s) (framePt %s %s) (framePt %s %s) (framePt %s %s)') %
           tuple(x for vv in (o, u, v, w) for x in ('true' if hex_ else 'false', vec(vv))),
           *[x for vv in (o, u, v, w) for x in ('true' if hex_ else 'false', vec(vv), euclid(hex_, vv))]))
    print(sym, 'copies', len(copyL), 'region', 'par' if par else 'prism', 'D', D, 'normals', len(normals), 'tets', tets)

body = '\n\n'.join(lib)
cases = '\n'.join('  · exact %s_region' % n[1] for n in names)
body += ('\n\ntheorem regions_filled : ∀ x ∈ goldbergRegions, FilledBy x.2.1 x.2.2.1 x.2.2.2 := by\n'
         '  intro x hx\n  simp only [goldbergRegions, List.mem_cons, List.not_mem_nil, or_false] at hx\n'
         '  rcases hx with %s\n%s\n' % (' | '.join(['rfl'] * len(names)), cases))
body += ('\n/-- controls: the 5-IV certificate with one copy left out, and with one copy twice, fails -/\n'
         'theorem rc5IV_drop_fails : ({ rc5IV with mots := rc5IV.mots.take 2 } : RCert).check = false := by decide +kernel\n\n'
         'theorem rc5IV_dup_fails : ({ rc5IV with mots := rc5IV.mots ++ rc5IV.mots.take 1 } : RCert).check = false := by\n'
         '  decide +kernel\n')
open('RegionCerts.body.txt', 'w').write(body)
open('regions.lean.txt', 'w').write(
    "/-- **Goldberg's counts** (Table 4 of paper #129, \"Region checked\"): entry, piece at the representative, "
    "Goldberg's `n` (or `p`), and the region he names -/\ndef goldbergRegions : List (String × Set Space × ℕ × Set Space) :=\n  [%s]\n"
    % ',\n   '.join(reg))
print('FINAL ok' if ok else 'FINAL FAIL')
