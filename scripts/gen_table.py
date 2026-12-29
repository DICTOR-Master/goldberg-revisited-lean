#!/usr/bin/env python3
"""Generate the Lean rows of Goldberg's Table II (paper #129, Theorem 2) and their proofs.

Reads the study's transcription of the printed table (GOLD in the study script pentahedra.py, vendored next to this
script) and its constructions. Usage: python3 gen_table.py GoldbergRevisited/Statement.lean OUTDIR; writes
  rows.lean.txt       : the Row definitions (in Statement.lean and Challenge.lean)
  TableRows.body.txt  : the body of GoldbergRevisited/TableRows.lean after its header (cell, sum, edge, corner proofs).
Prints FINAL ok when every printed cell gets the verdict of the study (309 agree, 25 disagree).
"""
import sys, os, re, itertools, math
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pentahedra as P
import sympy as sp

STMT = open(sys.argv[1]).read()          # GoldbergRevisited/Statement.lean
OUT = sys.argv[2]

R = Fr
ENTRIES = [  # sym, lean def, params (Fractions), construction, hex
    ('5-I', 'goldberg5I', [4, 1, 3, 1, 1, 3], lambda: P.c_5I(4, 1, 3, 1, 1, 3), False),
    ('5-II-1', 'goldberg5II1', [2, 1, R(1, 4), R(3, 2)], lambda: P.c_5II(2, 1, sp.Rational(1, 4), sp.Rational(3, 2)), False),
    ('5-II-0', 'goldberg5II0', [2, 1, R(1, 4)], lambda: P.c_5II(2, 1, sp.Rational(1, 4), sp.Rational(1, 2)), False),
    ('5-III', 'goldberg5III', [3, 1], lambda: P.c_5III(3, 1), False),
    ('5-IV', 'goldberg5IV', [3, 1], lambda: P.c_5IV(3, 1), False),
    ('5-V', 'goldberg5V', [], lambda: P.c_5V(), False),
    ('5-VI-1', 'goldberg5VI1', [R(1, 3)], lambda: P.c_5VI(sp.Rational(1, 3)), False),
    ('5-VI-0', 'goldberg5VI0', [], lambda: P.c_5VI(1), False),
    ('5-VII', 'goldberg5VII', [], lambda: P.c_5VII(), False),
    ('5-VIII-1', 'goldberg5VIII1', [1, R(1, 2), 4], lambda: P.c_5VIII(1, sp.Rational(1, 2), 4), False),
    ('5-VIII-0', 'goldberg5VIII0', [1, R(1, 2)], lambda: P.c_5VIII(1, sp.Rational(1, 2), sp.Rational(3, 2)), False),
    ('5-IX', 'goldberg5IX', [R(1, 2)], lambda: P.c_5IX(sp.Rational(1, 2)), False),
    ('5-X', 'goldberg5X', [R(1, 4)], lambda: P.c_5X(sp.Rational(1, 4)), False),
    ('5-XI', 'goldberg5XI', [R(1, 2), R(1, 3)], lambda: P.c_5XI(sp.Rational(1, 2), sp.Rational(1, 3)), True),
    ('5-XII', 'goldberg5XII', [R(1, 2), 1], lambda: P.c_5XII(sp.Rational(1, 2), 1), True),
    ('5-XIII-1', 'goldberg5XIII1', [R(1, 2), 1, R(1, 3)], lambda: P.c_5XIII(sp.Rational(1, 2), 1, sp.Rational(1, 3)), True),
    ('5-XIII-0', 'goldberg5XIII0', [R(1, 2), 1], lambda: P.c_5XIII(sp.Rational(1, 2), 1, 0), True),
    ('5-XIV-1', 'goldberg5XIV1', [R(1, 2), 1, R(1, 3)], lambda: P.c_5XIV(sp.Rational(1, 2), 1, sp.Rational(1, 3)), True),
    ('5-XIV-0', 'goldberg5XIV0', [R(1, 2), 1], lambda: P.c_5XIV(sp.Rational(1, 2), 1, 0), True),
]
DISAGREE = {  # (sym, isLen, col): class
    ('5-I', False, 2): 'A',
    ('5-II-1', False, 3): 'A', ('5-II-1', False, 4): 'A', ('5-II-1', True, 3): 'B', ('5-II-1', True, 5): 'B',
    ('5-II-0', False, 3): 'A', ('5-II-0', False, 4): 'A', ('5-II-0', True, 3): 'B', ('5-II-0', True, 5): 'B',
    ('5-III', False, 1): 'B', ('5-III', False, 3): 'B',
    ('5-VI-1', True, 3): 'B', ('5-VI-1', True, 4): 'B', ('5-VI-1', True, 5): 'B',
    ('5-VI-0', True, 0): 'C', ('5-VI-0', True, 2): 'C', ('5-VI-0', True, 4): 'C', ('5-VI-0', True, 3): 'B',
    ('5-VI-0', True, 5): 'B',
    ('5-VIII-1', False, 0): 'B', ('5-VIII-1', False, 5): 'B',
    ('5-VIII-0', False, 0): 'B', ('5-VIII-0', False, 5): 'B',
    ('5-XII', True, 3): 'B', ('5-XII', True, 4): 'B',
}
GREEK = {'alpha': 'α', 'beta': 'β', 'gamma': 'γ', 'xi': 'ξ', 'eta': 'η'}
TRUE_SUM = {'5-VIII-0': '45*pi/12'}

def F(x): return Fr(str(x)) if not isinstance(x, Fr) else x
def q(x):
    x = F(x)
    if x.denominator == 1: return str(x.numerator) if x >= 0 else '(%d)' % x.numerator
    return '(%d / %d)' % (x.numerator, x.denominator)
def ql(x):  # rational literal inside ((_ : ℚ) : ℝ)
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else '%d / %d' % (x.numerator, x.denominator)
def vec(v): return '![%s]' % ', '.join(q(x) for x in v)

# ------------------------------------------------------------------ parsing the printed strings
TOK = re.compile(r'\s*(\d+|[A-Za-z_]+|\*\*|[-+*/()])')
def tokens(s):
    out = []; i = 0
    while i < len(s):
        m = TOK.match(s, i)
        if not m: raise ValueError(s)
        out.append(m.group(1)); i = m.end()
    return out
def parse(s):
    t = tokens(s); pos = [0]
    def peek(): return t[pos[0]] if pos[0] < len(t) else None
    def eat(x=None):
        tok = t[pos[0]]; assert x is None or tok == x, (s, tok, x); pos[0] += 1; return tok
    def expr():
        a = term()
        while peek() in ('+', '-'):
            op = eat(); b = term(); a = ('add' if op == '+' else 'sub', a, b)
        return a
    def term():
        a = power()
        while peek() in ('*', '/'):
            op = eat(); b = power(); a = ('mul' if op == '*' else 'div', a, b)
        return a
    def power():
        a = factor()
        if peek() == '**':
            eat(); b = factor(); a = ('pow', a, b)
        return a
    def factor():
        tok = eat()
        if tok == '(':
            a = expr(); eat(')'); return a
        if tok.isdigit(): return ('num', Fr(int(tok)))
        if tok == 'pi': return ('pi',)
        if tok == 'sqrt':
            eat('('); a = expr(); eat(')'); return ('sqrt', a)
        return ('var', tok)
    a = expr(); assert pos[0] == len(t), s
    return a

def const(a):
    """numeric value of a pure number subtree, else None"""
    k = a[0]
    if k == 'num': return a[1]
    if k in ('add', 'sub', 'mul', 'div'):
        x, y = const(a[1]), const(a[2])
        if x is None or y is None: return None
        return {'add': x + y, 'sub': x - y, 'mul': x * y, 'div': x / y}[k]
    return None
def pimult(a):
    """q if the subtree is q*pi, else None"""
    k = a[0]
    if k == 'pi': return Fr(1)
    if k == 'mul':
        c, p = const(a[1]), pimult(a[2])
        if c is not None and p is not None: return c * p
        c, p = const(a[2]), pimult(a[1])
        if c is not None and p is not None: return c * p
    if k == 'div':
        c, p = const(a[2]), pimult(a[1])
        if c is not None and p is not None: return p / c
    return None

def toLE(a):
    c = const(a)
    if c is not None: return ('num', c)
    k = a[0]
    if k == 'var': return ('var', a[1])
    if k == 'sqrt':
        c = const(a[1])
        if c is not None: return ('rt', c)
        s = a[1]; assert s[0] == 'add' and s[1][0] == 'pow' and s[2][0] == 'pow', a
        return ('hyp', toLE(s[1][1]), toLE(s[2][1]))
    if k in ('add', 'sub'): return (k, toLE(a[1]), toLE(a[2]))
    if k == 'mul':
        c = const(a[1])
        if c is not None: return ('smul', c, toLE(a[2]))
        c = const(a[2]); assert c is not None, a
        return ('smul', c, toLE(a[1]))
    if k == 'div':
        c = const(a[2]); assert c is not None, a
        return ('smul', 1 / c, toLE(a[1]))
    raise ValueError(a)

def toAE(a):
    p = pimult(a)
    if p is not None: return ('pi', p)
    k = a[0]
    if k == 'var': return ('var', GREEK[a[1]])
    if k in ('add', 'sub'): return (k, toAE(a[1]), toAE(a[2]))
    if k == 'mul':
        c = const(a[1])
        if c is not None: return ('smul', c, toAE(a[2]))
        c = const(a[2]); assert c is not None, a
        return ('smul', c, toAE(a[1]))
    if k == 'div':
        c = const(a[2]); assert c is not None, a
        return ('smul', 1 / c, toAE(a[1]))
    raise ValueError(a)

def lean_expr(e):
    k = e[0]
    if k == 'len': return '.len %d' % e[1]
    if k == 'ang': return '.ang %d' % e[1]
    if k == 'var': return ".var '%s'" % e[1]
    if k == 'num': return '.num %s' % q(e[1])
    if k == 'rt': return '.rt %s' % q(e[1])
    if k == 'pi': return '.pi %s' % q(e[1])
    if k in ('add', 'sub', 'hyp'): return '.%s (%s) (%s)' % (k, lean_expr(e[1]), lean_expr(e[2]))
    if k == 'smul': return '.smul %s (%s)' % (q(e[1]), lean_expr(e[2]))
    raise ValueError(e)

# ------------------------------------------------------------------ real values (sympy, exact) and the Lean form of eval
def ev(e, defs, lens, angs, zero_vars=False, kind='L'):
    k = e[0]
    if k == 'len': return lens[e[1]]
    if k == 'ang': return angs[e[1]]
    if k == 'var':
        if zero_vars: return sp.Integer(0)
        return ev(defs[e[1]], defs, lens, angs, True, kind)
    if k == 'num': return sp.Rational(e[1].numerator, e[1].denominator)
    if k == 'rt': return sp.sqrt(sp.Rational(e[1].numerator, e[1].denominator))
    if k == 'pi': return sp.Rational(e[1].numerator, e[1].denominator) * sp.pi
    a = lambda x: ev(x, defs, lens, angs, zero_vars, kind)
    if k == 'add': return a(e[1]) + a(e[2])
    if k == 'sub': return a(e[1]) - a(e[2])
    if k == 'smul': return sp.Rational(e[1].numerator, e[1].denominator) * a(e[2])
    if k == 'hyp': return sp.sqrt(a(e[1]) ** 2 + a(e[2]) ** 2)
    raise ValueError(e)

def lean_eval(e, defs, rn, kind, zero_vars=False):
    """the term `LE.eval`/`AE.eval` unfolds to (for `show`)"""
    k = e[0]
    f = lambda x: lean_eval(x, defs, rn, kind, zero_vars)
    if k == 'len': return '%s.len %d' % (rn, e[1])
    if k == 'ang': return '%s.ang %d' % (rn, e[1])
    if k == 'var':
        if zero_vars: return '(0 : ℝ)'
        return lean_eval(defs[e[1]], defs, rn, kind, True)
    if k == 'num': return '((%s : ℚ) : ℝ)' % ql(e[1])
    if k == 'rt': return '√((%s : ℚ) : ℝ)' % ql(e[1])
    if k == 'pi': return '((%s : ℚ) : ℝ) * π' % ql(e[1])
    if k == 'add': return '(%s + %s)' % (f(e[1]), f(e[2]))
    if k == 'sub': return '(%s - %s)' % (f(e[1]), f(e[2]))
    if k == 'smul': return '(((%s : ℚ) : ℝ) * %s)' % (ql(e[1]), f(e[2]))
    if k == 'hyp': return '√(%s ^ 2 + %s ^ 2)' % (f(e[1]), f(e[2]))
    raise ValueError(e)

def lin_form(e, defs, zero_vars=False):
    """angle expression as {edge: coeff, 'pi': coeff}"""
    k = e[0]; out = {}
    def addto(d, c):
        for kk, v in d.items(): out[kk] = out.get(kk, 0) + c * v
    if k == 'ang': return {e[1]: Fr(1)}
    if k == 'pi': return {'pi': e[1]}
    if k == 'var': return {} if zero_vars else lin_form(defs[e[1]], defs, True)
    if k == 'add': addto(lin_form(e[1], defs, zero_vars), 1); addto(lin_form(e[2], defs, zero_vars), 1); return out
    if k == 'sub': addto(lin_form(e[1], defs, zero_vars), 1); addto(lin_form(e[2], defs, zero_vars), -1); return out
    if k == 'smul': addto(lin_form(e[2], defs, zero_vars), e[1]); return out
    raise ValueError(e)

# ------------------------------------------------------------------ geometry (exact, frame coordinates)
GQ = lambda hex_: ((lambda u, v: u[0]*v[0] + (u[0]*v[1] + u[1]*v[0]) / 2 + u[1]*v[1] + u[2]*v[2]) if hex_ else
                   (lambda u, v: u[0]*v[0] + u[1]*v[1] + u[2]*v[2]))
def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def cosND(g, p, qq, r, s):
    E, a, b = sub(qq, p), sub(r, p), sub(s, p)
    ee = g(E, E)
    n = g(a, b) - g(a, E) * g(b, E) / ee
    d = (g(a, a) - g(a, E) * g(a, E) / ee) * (g(b, b) - g(b, E) * g(b, E) / ee)
    return n, d

def sqfree(L):
    """L = q^2 m, m squarefree positive integer, q >= 0 rational"""
    a, b = L.numerator * L.denominator, L.denominator
    m, s = 1, 1; x = a; p = 2
    while p * p <= x:
        while x % (p * p) == 0: x //= p * p; s *= p
        p += 1
    m = x
    return Fr(s, b), m

def sym_cos(n, d): return sp.Rational(n.numerator, n.denominator) / sp.sqrt(sp.Rational(d.numerator, d.denominator))

# ------------------------------------------------------------------ templates of the pieces (Statement.lean)
def template(defname, params):
    m = re.search(r'^def %s ?(\(([^)]*) : ℝ\))? : Set Space :=\s*convexHull ℝ \{(.*?)\}\s*$' % defname, STMT, re.S | re.M)
    names = m.group(2).split() if m.group(2) else []
    body = m.group(3)
    pts = re.findall(r'!₂\[(.*?)\](?=,\s|$)', ' '.join(body.split()) + '')
    if not pts or len(pts) < 5:
        pts = [p for p in re.split(r'\],\s*!₂\[', ' '.join(body.split()).strip()[3:-1])]
    out = []
    for p_ in pts:
        s = p_
        for nm, val in zip(names, params):
            s = re.sub(r'(?<![\w₀-₉])%s(?![\w₀-₉])' % re.escape(nm), '(%s)' % (str(val) if F(val).denominator == 1 else '%d / %d' % (F(val).numerator, F(val).denominator)), s)
        out.append('!₂[%s]' % s)
    return out

def tmpl_value(t):
    s = t[3:-1].replace('√', 'sqrt')
    s = re.sub(r'sqrt(\d+)', r'sqrt(\1)', s)
    parts = []; depth = 0; cur = ''
    for ch in s:
        if ch == ',' and depth == 0: parts.append(cur); cur = ''; continue
        if ch in '([': depth += 1
        if ch in ')]': depth -= 1
        cur += ch
    parts.append(cur)
    return tuple(sp.nsimplify(sp.sympify(x.strip())) for x in parts)

def frame_value(hex_, v):
    v = [sp.Rational(F(x).numerator, F(x).denominator) for x in v]
    if hex_: return (v[0] + v[1] / 2, v[1] * sp.sqrt(3) / 2, v[2])
    return tuple(v)

# ------------------------------------------------------------------ main
rows_txt = []; lib = []; names = []
n_cells = 0; n_dis = 0; verdicts_ok = True
for sym, defn, params, cons, hex_ in ENTRIES:
    G = P.GOLD[sym]; rn = 'row' + sym.replace('-', '')
    names.append(rn)
    L = cons()
    labels = 'ABCDEF' if G['edges'] == P.E9 else 'ABCDE'
    corners = [tuple(F(x) for x in L[c]) for c in labels]
    g = GQ(hex_)
    # faces (affine invariant: plain cross products in frame coordinates)
    uniq = []
    for c in corners:
        if c not in uniq: uniq.append(c)
    faces = P.hull(uniq)
    fsets = [set(uniq[i] for i in f['verts']) for f in faces]
    edges = []
    for ed in G['edges']:
        pi_, qi = labels.index(ed[0]), labels.index(ed[1])
        if corners[pi_] == corners[qi]:
            edges.append((pi_, qi, pi_, qi)); continue
        fs = [fset for fset in fsets if corners[pi_] in fset and corners[qi] in fset]
        assert len(fs) == 2, (sym, ed)
        wit = []
        for fset in fs:
            cand = [i for i, c in enumerate(corners) if c in fset and c != corners[pi_] and c != corners[qi]]
            wit.append(cand[0])
        edges.append((pi_, qi, wit[0], wit[1]))
    if sym == '5-I':      # witnesses in the order of the prism lemma
        edges[6] = (0, 3, 1, 2); edges[7] = (1, 4, 0, 2); edges[8] = (2, 5, 0, 1)
    ne = len(edges)
    lenQ = [g(sub(corners[e[0]], corners[e[1]]), sub(corners[e[0]], corners[e[1]])) for e in edges]
    nd = [cosND(g, corners[e[0]], corners[e[1]], corners[e[2]], corners[e[3]]) if corners[e[0]] != corners[e[1]] else None
          for e in edges]
    lens_sym = [sp.sqrt(sp.Rational(x.numerator, x.denominator)) for x in lenQ]
    angs_sym = [sp.acos(sym_cos(*x)) if x else None for x in nd]
    # printed cells
    Lp = [None if x is None else toLE(parse(x)) for x in G['L']]
    Ap = [None if x is None else toAE(parse(x)) for x in G['A']]
    def lsub(e):
        return e
    # letter definitions: solve the defining cell for its letter
    ldefs = {}
    Lsyms = {i: sp.Symbol('L%d' % i, positive=True) for i in range(ne)}
    for let, cell in G['ldef']:
        if cell == '=0': ldefs[let] = sp.Integer(0); continue
        i = G['edges'].index(cell)
        x = sp.Symbol('X_' + let)
        def toS(e):
            k = e[0]
            if k == 'var': return x if e[1] == let else ldefs[e[1]]
            if k == 'len': return Lsyms[e[1]]
            if k == 'num': return sp.Rational(e[1].numerator, e[1].denominator)
            if k == 'rt': return sp.sqrt(sp.Rational(e[1].numerator, e[1].denominator))
            if k == 'add': return toS(e[1]) + toS(e[2])
            if k == 'sub': return toS(e[1]) - toS(e[2])
            if k == 'smul': return sp.Rational(e[1].numerator, e[1].denominator) * toS(e[2])
            raise ValueError(e)
        sol = sp.solve(sp.Eq(toS(Lp[i]), Lsyms[i]), x)
        assert len(sol) == 1, (sym, let, sol)
        ldefs[let] = sol[0]
    def symToLE(s):
        s = sp.expand(s)
        if s.is_Rational: return ('num', Fr(int(s.p), int(s.q)))
        terms = sp.Add.make_args(s)
        def one(t):
            c, rest = t.as_coeff_Mul()
            c = Fr(int(c.p), int(c.q))
            if rest == 1: return ('num', c)
            nm = str(rest); assert nm.startswith('L'), (sym, s)
            base = ('len', int(nm[1:]))
            return base if c == 1 else ('smul', c, base)
        pos = [t for t in terms if t.as_coeff_Mul()[0] > 0]
        neg = [t for t in terms if t.as_coeff_Mul()[0] < 0]
        acc = one(pos[0]) if pos else ('num', Fr(0))
        for t in pos[1:]: acc = ('add', acc, one(t))
        for t in neg: acc = ('sub', acc, one(-t))
        return acc
    ldefs = {k: (v if isinstance(v, tuple) else symToLE(v)) for k, v in ldefs.items()}
    adefs = {}
    Asyms = {i: sp.Symbol('T%d' % i) for i in range(ne)}
    for let, cell in G['adef']:
        i = G['edges'].index(cell); lt = GREEK[let]
        x = sp.Symbol('Y')
        def toSA(e):
            k = e[0]
            if k == 'var': return x if e[1] == lt else toSA(adefs[e[1]])
            if k == 'ang': return Asyms[e[1]]
            if k == 'pi': return sp.Rational(e[1].numerator, e[1].denominator) * sp.Symbol('PI')
            if k == 'add': return toSA(e[1]) + toSA(e[2])
            if k == 'sub': return toSA(e[1]) - toSA(e[2])
            if k == 'smul': return sp.Rational(e[1].numerator, e[1].denominator) * toSA(e[2])
            raise ValueError(e)
        sol = sp.solve(sp.Eq(toSA(Ap[i]), Asyms[i]), x)
        assert len(sol) == 1, (sym, let, sol)
        s = sp.expand(sol[0])
        terms = sp.Add.make_args(s)
        def oneA(t):
            c, rest = t.as_coeff_Mul(); c = Fr(int(c.p), int(c.q))
            if str(rest) == 'PI': return ('pi', c)
            base = ('ang', int(str(rest)[1:]))
            return base if c == 1 else ('smul', c, base)
        pos = [t for t in terms if t.as_coeff_Mul()[0] > 0]
        neg = [t for t in terms if t.as_coeff_Mul()[0] < 0]
        acc = oneA(pos[0]) if pos else ('pi', Fr(0))
        for t in pos[1:]: acc = ('add', acc, oneA(t))
        for t in neg: acc = ('sub', acc, oneA(-t))
        adefs[lt] = acc
    psum = toAE(parse(G['S']))
    tsum = toAE(parse(TRUE_SUM.get(sym, G['S'])))
    # ---------- verdicts (exact, sympy)
    cells = [(True, i) for i in range(ne) if Lp[i] is not None] + [(False, i) for i in range(ne)]
    verdict = {}
    for (isL, i) in cells:
        if isL:
            v = sp.nsimplify(ev(Lp[i], ldefs, lens_sym, angs_sym) - lens_sym[i])
            ok = abs(sp.N(v, 60)) < 1e-40 and sp.simplify(v) == 0
        else:
            if Ap[i] is None: ok = corners[edges[i][0]] == corners[edges[i][1]]
            else:
                v = ev(Ap[i], adefs, lens_sym, angs_sym) - angs_sym[i]
                ok = abs(sp.N(v, 60)) < 1e-40
        verdict[(isL, i)] = ok
        exp = (sym, isL, i) not in DISAGREE
        if ok != exp:
            verdicts_ok = False; print('VERDICT MISMATCH', sym, isL, i, ok)
    n_cells += len(cells); n_dis += sum(1 for c in cells if not verdict[c])
    # ---------- the row definition
    def lc(x): return '.blank' if x is None else '.val (%s)' % lean_expr(x)
    def ac(x): return '.noEdge' if x is None else '.val (%s)' % lean_expr(x)
    prm = ' '.join(q(x) for x in params)
    rows_txt.append(
        'def %s : Row :=\n  { sym := "%s", hex := %s, piece := %s%s,\n    corners := [%s], edges := [%s],\n'
        '    lens := [%s],\n    angs := [%s],\n    ldefs := [%s], adefs := [%s], printedSum := %s, trueSum := %s }\n'
        % (rn, sym, 'true' if hex_ else 'false', defn, (' ' + prm) if prm else '',
           ', '.join(vec(c) for c in corners), ', '.join('(%d, %d, %d, %d)' % e for e in edges),
           ', '.join(lc(x) for x in Lp), ', '.join(ac(x) for x in Ap),
           ', '.join("('%s', %s)" % (k, lean_expr(v)) for k, v in ldefs.items()),
           ', '.join("('%s', %s)" % (k, lean_expr(v)) for k, v in adefs.items()),
           lean_expr(psum), lean_expr(tsum)))
    # ---------- library proofs
    out = []
    out.append('/-! ### %s -/\n' % sym)
    nf = {}
    for i in range(ne):
        if lenQ[i] == 0: continue
        qq, m = sqfree(lenQ[i]); nf[i] = (qq, m)
        out.append('theorem %s_l%d : %s.len %d = ((%s : ℚ) : ℝ) * √((%d : ℚ) : ℝ) := %s.len_nf %d %s %d (by decide +kernel)'
                   % (rn, i, rn, i, ql(qq), m, rn, i, q(qq), m))
    for i in range(ne):
        if nd[i] is None: continue
        n_, d_ = nd[i]
        out.append('theorem %s_a%d : %s.ang %d = arccos (((%s : ℚ) : ℝ) / √((%s : ℚ) : ℝ)) :=\n  %s.ang_nf %d %s %s (by decide +kernel)'
                   % (rn, i, rn, i, ql(n_), ql(d_), rn, i, q(n_), q(d_)))
    # angle facts: each edge related to earlier ones, or new
    facts = []; basis = []; rep = {}  # rep[i] = lin form over basis + pi
    CONST = [(Fr(1, 2), 'arccos_pi_div_two_of', lambda n, d: n == 0),
             (Fr(1, 3), 'arccos_pi_div_three_of', lambda n, d: n > 0 and 4 * n * n == d),
             (Fr(2, 3), 'arccos_two_pi_div_three_of', lambda n, d: n < 0 and 4 * n * n == d),
             (Fr(1, 4), 'arccos_pi_div_four_of', lambda n, d: n > 0 and 2 * n * n == d),
             (Fr(3, 4), 'arccos_three_pi_div_four_of', lambda n, d: n < 0 and 2 * n * n == d)]
    PIS = {Fr(1, 2): 'π / 2', Fr(1, 3): 'π / 3', Fr(2, 3): '2 * π / 3', Fr(1, 4): 'π / 4', Fr(3, 4): '3 * π / 4'}
    def addf(name, stmt, proof): facts.append(name); out.append('theorem %s : %s := by\n  %s' % (name, stmt, proof))
    for i in range(ne):
        if nd[i] is None: continue
        n, d = nd[i]; done = False
        for val, lem, test in CONST:
            if test(n, d):
                if lem == 'arccos_pi_div_two_of':
                    addf('%s_f%d' % (rn, i), '%s.ang %d = %s' % (rn, i, PIS[val]),
                         'rw [%s_a%d] <;> exact arccos_pi_div_two_of (by decide +kernel)' % (rn, i))
                else:
                    addf('%s_f%d' % (rn, i), '%s.ang %d = %s' % (rn, i, PIS[val]),
                         'rw [%s_a%d] <;> exact %s (by decide +kernel)' % (rn, i, lem))
                rep[i] = {'pi': val}; done = True; break
        if done: continue
        for j in range(i):
            if nd[j] is None: continue
            m_, e_ = nd[j]
            fa, fb = '%s_a%d' % (rn, i), '%s_a%d' % (rn, j)
            if n * n * e_ == m_ * m_ * d and n * m_ >= 0:
                addf('%s_f%d' % (rn, i), '%s.ang %d = %s.ang %d' % (rn, i, rn, j),
                     'rw [%s, %s] <;> exact arccos_eq_of (by decide +kernel)' % (fa, fb))
                rep[i] = dict(rep[j]); done = True; break
            if n * n * e_ == m_ * m_ * d and n * m_ <= 0:
                addf('%s_f%d' % (rn, i), '%s.ang %d = π - %s.ang %d' % (rn, i, rn, j),
                     'rw [%s, %s] <;> exact arccos_supp_of (by decide +kernel)' % (fa, fb))
                rep[i] = {k: -v for k, v in rep[j].items()}; rep[i]['pi'] = rep[i].get('pi', 0) + 1; done = True; break
            if n >= 0 and m_ >= 0 and n * n / d + m_ * m_ / e_ == 1:
                addf('%s_f%d' % (rn, i), '%s.ang %d + %s.ang %d = π / 2' % (rn, i, rn, j),
                     'rw [%s, %s] <;> exact arccos_comp_of (by decide +kernel)' % (fa, fb))
                rep[i] = {k: -v for k, v in rep[j].items()}; rep[i]['pi'] = rep[i].get('pi', 0) + Fr(1, 2); done = True; break
            k1 = 1 - 2 * m_ * m_ / e_
            if m_ >= 0 and m_ * m_ <= e_ and n * n == k1 * k1 * d and n * k1 >= 0:   # i = pi - 2 j
                addf('%s_f%d' % (rn, i), '%s.ang %d = π - 2 * %s.ang %d' % (rn, i, rn, j),
                     'rw [%s, %s] <;> exact arccos_dbl_of (by decide +kernel)' % (fa, fb))
                rep[i] = {k: -2 * v for k, v in rep[j].items()}; rep[i]['pi'] = rep[i].get('pi', 0) + 1; done = True; break
            k2 = 2 * m_ * m_ / e_ - 1
            if m_ <= 0 and m_ * m_ <= e_ and n * n == k2 * k2 * d and n * k2 >= 0:   # i = 2 pi - 2 j
                addf('%s_f%d' % (rn, i), '%s.ang %d = 2 * π - 2 * %s.ang %d' % (rn, i, rn, j),
                     'rw [%s, %s] <;> exact arccos_dbl2_of (by decide +kernel)' % (fa, fb))
                rep[i] = {k: -2 * v for k, v in rep[j].items()}; rep[i]['pi'] = rep[i].get('pi', 0) + 2; done = True; break
            k3 = 1 - 2 * n * n / d
            if n >= 0 and n * n <= d and m_ * m_ == k3 * k3 * e_ and m_ * k3 >= 0:   # j = pi - 2 i
                addf('%s_f%d' % (rn, i), '%s.ang %d = π - 2 * %s.ang %d' % (rn, j, rn, i),
                     'rw [%s, %s] <;> exact arccos_dbl_of (by decide +kernel)' % (fb, fa))
                # i = (pi - j)/2
                rep[i] = {k: -v / 2 for k, v in rep[j].items()}; rep[i]['pi'] = rep[i].get('pi', 0) + Fr(1, 2); done = True; break
        if done: continue
        if sym == '5-I' and i == 8:
            addf('%s_f8' % rn, '%s.ang 8 = π - %s.ang 6 - %s.ang 7' % (rn, rn, rn), 'PRISM')
            rep[8] = {'pi': Fr(1)}
            for k, v in rep[6].items(): rep[8][k] = rep[8].get(k, 0) - v
            for k, v in rep[7].items(): rep[8][k] = rep[8].get(k, 0) - v
            continue
        basis.append(i); rep[i] = {i: Fr(1)}
    # check reps numerically
    for i, r_ in rep.items():
        val = sum((sp.pi if k == 'pi' else angs_sym[k]) * sp.Rational(v.numerator, v.denominator) for k, v in r_.items())
        assert abs(sp.N(val - angs_sym[i], 50)) < 1e-30, (sym, i, r_)
    factlist = ', '.join(facts)
    def reduce(form):
        """substitute reps into a linear form over edges -> form over basis + pi"""
        out_ = {}
        for k, v in form.items():
            if k == 'pi': out_['pi'] = out_.get('pi', 0) + v; continue
            for kk, vv in rep[k].items(): out_[kk] = out_.get(kk, 0) + v * vv
        return {k: v for k, v in out_.items() if v != 0}
    def negation(rel, hname):
        """rel: form == 0 over basis (+pi), false. Return Lean lines proving False from `hname : ...` and facts."""
        bs = [k for k in rel if k != 'pi']
        if len(bs) == 1:
            b = bs[0]; val = -rel.get('pi', 0) / rel[b]
            if val == Fr(1, 2):
                return ['have hn : %s.ang %d ≠ π / 2 := by rw [%s_a%d] <;> exact arccos_ne_pi_div_two_of (by decide +kernel)' % (rn, b, rn, b),
                        'exact hn (by linarith [%s])' % ', '.join(facts + [hname])]
            lem, (cn, cd) = {Fr(1, 4): ('arccos_pi_div_four_of', (1, 2)), Fr(1, 3): ('arccos_pi_div_three_of', (1, 4)),
                             Fr(3, 4): ('arccos_three_pi_div_four_of', (-1, 2)), Fr(2, 3): ('arccos_two_pi_div_three_of', (-1, 4))}[val]
            return ['have hc : arccos (((%d : ℚ) : ℝ) / √((%d : ℚ) : ℝ)) = %s := %s (by decide +kernel)' % (cn, cd, PIS[val], lem),
                    'have hn : %s.ang %d ≠ %s := by\n    rw [%s_a%d, ← hc] <;> exact arccos_ne_of (by decide +kernel)' % (rn, b, PIS[val], rn, b),
                    'exact hn (by linarith [%s])' % ', '.join(facts + [hname])]
        if len(bs) == 2 and rel[bs[0]] == -rel[bs[1]] and rel.get('pi', 0) == 0:
            b1, b2 = bs
            return ['have hn : %s.ang %d ≠ %s.ang %d := by rw [%s_a%d, %s_a%d] <;> exact arccos_ne_of (by decide +kernel)'
                    % (rn, b1, rn, b2, rn, b1, rn, b2),
                    'exact hn (by linarith [%s])' % ', '.join(facts + [hname])]
        raise ValueError((sym, rel))
    # cells
    cell_names = []
    for (isL, i) in cells:
        good = verdict[(isL, i)]
        nm = '%s_%s%s%d' % (rn, 'c' if good else 'n', 'L' if isL else 'A', i)
        cell_names.append((isL, i, nm, good))
        if isL:
            rhs = lean_eval(Lp[i], ldefs, rn, 'L')
            used = sorted(set(int(x) for x in re.findall(r'%s\.len (\d+)' % rn, rhs)) | {i})
            rws = ', '.join('%s_l%d' % (rn, k) for k in used if k in nf)
            hyp = []
            e = Lp[i]
            if good:
                body = 'show %s.len %d = %s\n  ' % (rn, i, rhs)
                if e[0] == 'hyp':
                    (a1, a2) = (ldefs[e[1][1]], ldefs[e[2][1]])
                    k1, k2 = a1[1], a2[1]
                    (q1, m1), (q2, m2), (q0, m0) = nf[k1], nf[k2], nf[i]
                    body += 'rw [%s, hyp_nf %s %d %s %d %s %d (by decide +kernel)]' % (rws, q(q1), m1, q(q2), m2, q(q0), m0)
                else:
                    body += ('rw [%s] <;> ' % rws if rws else '') + '(try push_cast) <;> (try simp only [Real.sqrt_one, mul_one]) <;> (try ring_nf)'
                    if lenQ[i] == 0:
                        body = 'show %s.len %d = %s\n  rw [%s.len_eq, show %s.lenQ %d = 0 by decide +kernel]; push_cast; simp' % (rn, i, rhs, rn, rn, i)
            else:
                body = 'show %s.len %d ≠ %s\n  rw [%s]\n  push_cast\n  apply ne_of_sq_ne (by positivity) (by positivity)\n  norm_num [mul_pow, div_pow]' % (rn, i, rhs, rws)
            out.append('theorem %s : %s%s.holds (true, %d) := by\n  %s' % (nm, '' if good else '¬ ', rn, i, body))
        else:
            if Ap[i] is None:
                out.append('theorem %s : %s.holds (false, %d) := rfl' % (nm, rn, i))
                continue
            rhs = lean_eval(Ap[i], adefs, rn, 'A')
            if good:
                out.append('theorem %s : %s.holds (false, %d) := by\n  show %s.ang %d = %s\n  (try push_cast)\n  linarith [%s]'
                           % (nm, rn, i, rn, i, rhs, factlist))
            else:
                form = lin_form(Ap[i], adefs)
                form[i] = form.get(i, 0) - 1          # printed - actual = 0 claimed
                rel = reduce(form)
                lines = negation(rel, 'h')
                out.append('theorem %s : ¬ %s.holds (false, %d) := by\n  show %s.ang %d ≠ %s\n  intro h\n  push_cast at h\n  %s'
                           % (nm, rn, i, rn, i, rhs, '\n  '.join(lines)))
    # cells theorem
    cl = ', '.join('(%s, %d)' % ('true' if a else 'false', b) for (a, b) in cells)
    case_lines = []
    for (isL, i, nm, good) in cell_names:
        case_lines.append('  · exact %s %s (by decide)' % ('iff_of_true' if good else 'iff_of_false', nm))
    out.append('theorem %s_cells : ∀ c ∈ %s.cells, (%s.holds c ↔ (%s.sym, c) ∉ goldbergDisagreements) := by\n'
               '  intro c hc\n  rw [show %s.cells = [%s] by decide] at hc\n'
               '  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc\n  rcases hc with %s\n%s'
               % (rn, rn, rn, rn, rn, cl, ' | '.join(['rfl'] * len(cells)), '\n'.join(case_lines)))
    # sums
    real_edges = [i for i in range(ne) if Ap[i] is not None]
    asum = ' + '.join('%s.ang %d' % (rn, i) for i in real_edges)
    sum_show = '(' * 0 + ''.join('%s.ang %d + (' % (rn, i) for i in real_edges) + '0' + ')' * len(real_edges)
    trhs = lean_eval(tsum, adefs, rn, 'A'); prhs = lean_eval(psum, adefs, rn, 'A')
    out.append('theorem %s_sum : %s.angleSum = %s.trueSum.eval %s.adefs %s.ang := by\n  show %s = %s\n  push_cast\n  linarith [%s]'
               % (rn, rn, rn, rn, rn, sum_show, trhs, factlist))
    psum_ok = (sym != '5-VIII-0')
    if psum_ok:
        out.append('theorem %s_psum : (%s.angleSum = %s.printedSum.eval %s.adefs %s.ang ↔ %s.sym ≠ "5-VIII-0") := by\n'
                   '  refine iff_of_true ?_ (by decide)\n  show %s = %s\n  push_cast\n  linarith [%s]'
                   % (rn, rn, rn, rn, rn, rn, sum_show, prhs, factlist))
    else:
        out.append('theorem %s_psum : (%s.angleSum = %s.printedSum.eval %s.adefs %s.ang ↔ %s.sym ≠ "5-VIII-0") := by\n'
                   '  refine iff_of_false ?_ (by decide)\n  show %s ≠ %s\n  intro h\n  push_cast at h\n  linarith [%s, Real.pi_pos]'
                   % (rn, rn, rn, rn, rn, rn, sum_show, prhs, factlist))
    # his row sum
    rs_terms = []
    for i in range(ne):
        rs_terms.append(lean_eval(Ap[i], adefs, rn, 'A') if Ap[i] is not None else '0')
    rs_show = ''.join('%s + (' % t for t in rs_terms) + '0' + ')' * ne
    rowform = {}
    for i in range(ne):
        if Ap[i] is None: continue
        for k, v in lin_form(Ap[i], adefs).items(): rowform[k] = rowform.get(k, 0) + v
    pform = lin_form(psum, adefs)
    diff = dict(rowform)
    for k, v in pform.items(): diff[k] = diff.get(k, 0) - v
    rel = reduce(diff)
    rs_ok = (len(rel) == 0)
    expect_rs = sym not in ('5-I', '5-VIII-0')
    assert rs_ok == expect_rs, (sym, rel)
    if rs_ok:
        out.append('theorem %s_rowsum : (%s.rowSum = %s.printedSum.eval %s.adefs %s.ang ↔ %s.sym ∉ ["5-I", "5-VIII-0"]) := by\n'
                   '  refine iff_of_true ?_ (by decide)\n  show %s = %s\n  push_cast\n  linarith [%s]'
                   % (rn, rn, rn, rn, rn, rn, rs_show, prhs, factlist))
    else:
        if list(rel.keys()) == ['pi']:
            lines = ['linarith [%s, Real.pi_pos]' % ', '.join(facts + ['h'])]
        else:
            lines = negation(rel, 'h')
        out.append('theorem %s_rowsum : (%s.rowSum = %s.printedSum.eval %s.adefs %s.ang ↔ %s.sym ∉ ["5-I", "5-VIII-0"]) := by\n'
                   '  refine iff_of_false ?_ (by decide)\n  show %s ≠ %s\n  intro h\n  push_cast at h\n  %s'
                   % (rn, rn, rn, rn, rn, rn, rs_show, prhs, '\n  '.join(lines)))
    # corners and edges
    tmpl = template(defn, params)
    tvals = [tmpl_value(t) for t in tmpl]
    hs = []
    for k, c in enumerate(corners):
        fv = frame_value(hex_, c)
        j = [jj for jj, tv in enumerate(tvals) if all(sp.simplify(a - b) == 0 for a, b in zip(fv, tv))]
        assert j, (sym, k, fv, tvals)
        hs.append('  have h%d : framePt %s %s = %s := by\n    ext i; fin_cases i <;> simp [framePt] <;> ring_nf'
                  % (k, 'true' if hex_ else 'false', vec(c), tmpl[j[0]]))
    out.append('theorem %s_link : convexHull ℝ %s.cornerSet = %s.piece := by\n%s\n'
               '  show convexHull ℝ {z | ∃ v ∈ [%s], z = framePt %s v} = %s%s\n  unfold %s\n  congr 1\n  ext z\n'
               '  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,\n'
               '    Set.mem_insert_iff, Set.mem_singleton_iff, %s]\n  all_goals tauto'
               % (rn, rn, rn, '\n'.join(hs), ', '.join(vec(c) for c in corners), 'true' if hex_ else 'false', defn,
                  (' ' + prm) if prm else '', defn, ', '.join('h%d' % k for k in range(len(corners)))))
    edge_cases = []
    for i in range(ne):
        if Ap[i] is None: edge_cases.append('  · exact absurd he (by decide)')
        else: edge_cases.append('  · exact %s.isEdgeOf_of %d (by decide +kernel)' % (rn, i))
    out.append('theorem %s_edges : ∀ e < %s.angs.length, %s.isEdge e = true → IsEdgeOf (convexHull ℝ %s.cornerSet)\n'
               '    (%s.pt (%s.edge e).1) (%s.pt (%s.edge e).2.1) (%s.pt (%s.edge e).2.2.1) (%s.pt (%s.edge e).2.2.2) := by\n'
               '  intro e hlt he\n  have hl : %s.angs.length = %d := rfl\n  rw [hl] at hlt\n  interval_cases e\n%s'
               % ((rn,) * 12 + (rn, ne, '\n'.join(edge_cases))))
    lib.append('\n\n'.join(out))

# the prism fact of 5-I
PRISM = ('rw [show row5I.ang 8 = π - row5I.ang 6 - row5I.ang 7 from by\n'
         '    have := row5I_prism\n    linarith]')
txt = '\n\n'.join(lib)
txt = txt.replace('theorem row5I_f8 : row5I.ang 8 = π - row5I.ang 6 - row5I.ang 7 := by\n  PRISM',
                  'theorem row5I_f8 : row5I.ang 8 = π - row5I.ang 6 - row5I.ang 7 := by\n  linarith [row5I_prism]')
dis = sorted(DISAGREE.items(), key=lambda kv: ([e[0] for e in ENTRIES].index(kv[0][0]), not kv[0][1], kv[0][2]))
rows_out = '\n'.join(rows_txt)
rows_out += '\n/-- the nineteen rows of Goldberg\'s Table II (1972 parts 1 and 2, 1974 part 3) -/\ndef goldbergTable : List Row :=\n  [%s]\n' % (
    ',\n   '.join(', '.join(names[i:i + 7]) for i in range(0, len(names), 7)))
rows_out += ('\n/-- the cells that disagree with Goldberg\'s construction (Table 3 of paper #129): symbol, `(true, e)` the length '
             'and `(false, e)` the angle of column `e` -/\ndef goldbergDisagreements : List (String × Bool × ℕ) :=\n  [%s]\n'
             % ',\n   '.join(', '.join('("%s", %s, %d)' % (k[0], 'true' if k[1] else 'false', k[2]) for k, _ in dis[i:i + 4])
                              for i in range(0, len(dis), 4)))
open(os.path.join(OUT, 'rows.lean.txt'), 'w').write(rows_out)
open(os.path.join(OUT, 'TableRows.body.txt'), 'w').write(txt)
print('cells', n_cells, 'disagree', n_dis)
print('FINAL ok' if verdicts_ok and n_cells == 334 and n_dis == 25 else 'FINAL FAIL')
