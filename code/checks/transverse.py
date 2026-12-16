"""Rational enclosures for the transverse quadratic and height."""
from fractions import Fraction as F
from functools import lru_cache

from project import pin, band, D, coordinates, matrices
from ellipsoid import (mv, norm2, scale, move, plus, times, tr, outer, identity, dot,
                       solve, square_root, require)
from .projection import reject


class Box:
    """Closed intervals, rounded outwards on a fixed decimal grid."""
    den = 10**90

    def __init__(self, a, b=None):
        if b is None:
            b = a
        require(type(a) in (int, F) and type(b) in (int, F) and a <= b)
        self.l = F((a*self.den)//1, self.den)
        self.h = F(-((-b*self.den)//1), self.den)

    def __eq__(self, other):
        return isinstance(other, Box) and (self.l, self.h) == (other.l, other.h)

    def __add__(self, other):
        b = enclose(other)
        return Box(self.l+b.l, self.h+b.h)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.h, -self.l)

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        b = enclose(other)
        v = (self.l*b.l, self.l*b.h, self.h*b.l, self.h*b.h)
        return Box(min(v), max(v))

    __rmul__ = __mul__

    def inv(self):
        require(self.l*self.h > 0)
        return Box(F(1, self.h), F(1, self.l))

    def root(self):
        return Box(square_root(self.l, self.den)[0], square_root(self.h, self.den)[1])

    def inside(self, low, high):
        require(low < self.l <= self.h < high)

    def digits(self, k):
        f = 10**k
        a = self.l*f//1
        require(a == self.h*f//1)
        return a


def enclose(x):
    return x if isinstance(x, Box) else Box(x)


def mm(a, b):
    return tuple(mv(tr(b), row) for row in a)


def congruence(a, columns):
    return mm(mm(columns, a), tr(columns))


def eliminate(a, b):
    """Enclose a positive determinant and a solution by symmetric elimination."""
    n = len(a)
    require(tuple(a) == tr(a) and len(b) == n)
    u = [list(map(enclose, row)) for row in a]
    v = list(map(enclose, b))
    det = Box(1)
    for i in range(n):
        p = u[i][i]
        require(p.l > 0)
        det = det*p
        for j in range(i+1, n):
            q = u[j][i]*p.inv()
            for k in range(i+1, n):
                u[j][k] -= q*u[i][k]
            v[j] -= q*v[i]
    x = [0]*n
    for i in reversed(range(n)):
        x[i] = (v[i]-dot(u[i][i+1:], x[i+1:]))*u[i][i].inv()
    return det, tuple(x)


def symmetric(a):
    # A product of intervals can give different enclosures above and below
    # the diagonal. Use the upper one for both entries of a symmetric form.
    return tuple(tuple(a[min(i, j)][max(i, j)] for j in range(len(a)))
                 for i in range(len(a)))


def corner(a):
    return tuple(row[:-1] for row in a[:-1])


@lru_cache(maxsize=1)
def frame():
    l, r, q, k = pin(275)
    t, xi = Box(l, r), Box(*q).root()
    p = (1-t.inv())*F(1, 2)
    loss = xi*Box(*k)
    factor = xi*Box(*band(D, l, r)).inv()
    v = tuple(factor*Box(*band(row, l, r)) for row in coordinates())+(Box(0),)
    b, diff = matrices()
    m = times(-1, diff)
    j = plus(times(-1, b), p, m)
    phi = scale(12, mv(m, v))
    cols = tuple(move(row, -u, v) for row, u in zip(identity(7), phi, strict=True))
    cols = cols[:5]+cols[6:]
    qj = symmetric(congruence(j, cols))
    qm = symmetric(congruence(m, cols))
    c = corner(qj)
    det, z = eliminate(c, scale(F(-1, 2), qj[-1][:-1]))
    m0 = qj[-1][-1]*F(1, 4)-norm2(c, z)
    ell = F(1, 72)+F(1, 28)*p+(45*p-19)*F(1, 4)
    height = F(5, 8)+p*F(1, 8)-m0-ell
    return t, xi, p, loss, v, phi, j, cols, qm, c, det, z, m0, ell, height


def certify_metric(qm, c, z, margin):
    eliminate(plus(c, -margin, identity(5)), (0,)*5)
    # w = D(z0 + u, 1/2). Majorize both signs of M(w).
    columns = (*identity(6)[:5], (*z, F(1, 2)))
    shifted = symmetric(congruence(qm, columns))
    cap = tuple((*scale(14, row), 0) for row in c)+((0, 0, 0, 0, 0, 1),)
    for s in (-1, 1):
        eliminate(plus(cap, s, shifted), (0,)*6)


SHORT = ((-2, 0, 4, 0, -4, 1), (-1, 5, 7, -1, -9, 0), (-4, 0, 6, -3, -10, 4),
         (1, 0, 1, -1, -5, 3), (5, 2, -3, 5, 6, -3), (-6, -2, 9, -8, -17, 7))


def isolation(j, phi, basis=SHORT):
    # For any difference in the short cylinder, test an enclosing ellipsoid.
    den = 10**12
    a = tuple(tuple(F(v.digits(12), den) for v in r) for r in corner(j))
    f = tuple(F(v.digits(12), den) for v in phi[:6])
    g = plus(a, 10**6, outer(f, f))
    require(360**2*F(1, den)+10**6*F(361, den)**2 < F(1, 1000))
    require(abs(solve(basis, (0,)*6)[0]) == 1)
    a = congruence(g, basis)
    last = 1
    for i in range(1, 7):
        v = solve(tuple(row[:i] for row in a[:i]), (0,)*i)[0]
        require(5*v > 9*last)
        last = v


def verify():
    t, xi, p, b, v, phi, j, cols, qm, c, det, z, m0, ell, height = frame()
    t.inside(6, 7)
    xi.inside(F(148, 1000), F(15, 100))
    p.inside(F(42522410, 10**8), F(42522411, 10**8))
    b.inside(0, F(8, 1000))
    v[5].inside(F(54, 100), F(55, 100))
    for u in (*v, *z):
        u.inside(-1, 1)
    for r in cols:
        for u in r:
            u.inside(-2, 2)
    ell.inside(F(62, 1000), F(63, 1000))
    height.inside(F(621261654485482829522997, 10**24),
                  F(621261654485482829522998, 10**24))
    require(det.l > 0)
    certify_metric(qm, c, z, F(1, 100))
    isolation(j, phi)
    bad = reject(certify_metric, qm, c, z, F(11, 1000))
    bad += reject(eliminate, ((1, 2), (2, 3)), (0, 0))
    bad += reject(isolation, j, phi, identity(6))
    bad += reject(Box(-1, 0).inv)
    bad += reject(Box(0, 1).digits, 0)
    print("[CERTIFIED] transverse determinant, m0, ell, height, floors in units of 10^-24")
    print(*(x.digits(24) for x in (det, m0, ell, height)))
    print("[CERTIFIED] C > I/100, |M(w)| <= 14 E + 1, isolated zero difference, rejected", bad)
