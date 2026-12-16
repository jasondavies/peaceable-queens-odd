"""The sextic, its distinguished ray and the two homogeneous quadratics.

All coefficient lists are descending except for the output of interpolate.
"""
from fractions import Fraction as F
from ellipsoid import require


# Coefficients are in descending order.
P = (1, 134, -1101, 556, 3703, -1698, -27)
D = (7, 450, -2357, 2312, 1345, -186, -3)
J = (21, 5, -192, -232, 171, 3)
BASIS = (
    (7, -154, -395, 788, 1169, 150, 3),
    (-5, 277, -702, 910, -1645, 45, 0),
    (-9, 632, -1445, 580, -671, -204, -3),
    (-5, 291, -466, -578, 695, 63, 0),
    (-9, 28, 517, -944, -847, 132, 3),
    (5, -392, 995, -1960, 3147, -224, -3),
    (5, -392, 115, 1208, 443, -256, -3))
UNITS = tuple(tuple(F(i == j) for i in range(10)) for j in range(10))
LO = F(6686646783415117158328016374, 10**27)
HI = LO+F(1, 10**27)


def at(a, t):
    y = F(0)
    for v in a:
        y = y*t+v
    return y


def diff(a):
    return tuple(x*(len(a)-1-j) for j, x in enumerate(a[:-1]))


def params(t):
    p = F(t-1, 2*t)
    q = 1-p
    d = q-p
    k = F(q*d, 2*(2*p-q))
    den = at(D, t)
    theta = F((t-1)*at(J, t), t*den)
    mu = F(at(P, t), 2*den)
    ray = tuple(F(at(coeff, t), den) for coeff in BASIS)
    return p, q, d, k, theta, mu, ray


def coordinates(x):
    h, a, b, c, s, l, r = x
    m = F(h+3*a-2*b+3*c+s+2*l+2*r, 3)
    return m, m+b-h, h+b-s


def cut(t):
    p, q, d, k, theta, mu, ray = params(t)
    h, a, b, c, s, l, r = ray
    m, _, _ = coordinates(ray)
    return (h, a, b, c, m, l, r, F(theta, p), F(theta, d), F(0))


def band(v, a, b):
    # Horner intervals on positive arguments.
    lo, hi = F(0), F(0)
    require(0 < a <= b)
    for x in v:
        lo = lo*(a if lo >= 0 else b)+x
        hi = hi*(b if hi >= 0 else a)+x
    return lo, hi


def interpolate(values):
    # Polynomial coefficients in increasing order. Nodes 7,8,...,13.
    out = [F(0)]*7
    basis = [F(1)]
    for i, value in enumerate(values, 7):
        error = value-at(reversed(out), i)
        coeff = F(error, at(reversed(basis), i))
        for j, x in enumerate(basis):
            out[j] += coeff*x
        basis = [u-i*v for u, v in zip([0, *basis], [*basis, 0], strict=True)]
    require(all(u.denominator == 1 for u in out))
    return [int(u) for u in out]


def nearest(v):
    return (2*v.numerator+v.denominator)//(2*v.denominator)


def combine(a, b):
    return tuple(u+v for u, v in zip(a, b, strict=True))


def forms(t):
    h, a, b, c, m, l, r, i, j, g = t
    s = g-h-3*a+2*b-3*c-2*l+3*m-2*r
    u = b-h
    v = m+u+i+j
    e = h+b-s
    common = -F(1, 2)*(h*h+a*a+b*b+c*c)-F(1, 4)*s*s
    w = (common-F(1, 4)*l*l-F(1, 2)*r*r+h*a+c*s-a*m+h*r-b*l+F(1, 2)*s*l
         +F(1, 2)*(-(u+i)**2+(u-j)**2-(u-v)**2))
    z = (common-F(1, 2)*l*l-F(1, 4)*r*r+h*c+a*s-c*m+h*l-b*r+F(1, 2)*s*r
         +F(1, 2)*(v*v-j*j)-F(1, 4)*(v-e)**2)
    return w, z


def bilinear(f, a, b):
    return f(combine(a, b))-f(a)-f(b)


def matrix(f, units):
    return tuple(tuple(F(bilinear(f, a, b), 2) for b in units) for a in units)


def pi(v):
    h, a, b, c, m, l, r, i, j = v[:9]
    return a+h+r, b+h+r-j, c-h-j, m, l+2*h+j, i-r-2*h+j


ACTIVE = (1, 2, 3, 4, 5, 7)
KERNEL = (
    (-1, -1, -1, -1, 0, 2, 2, 0, 0),
    (0, -1, -1, 0, 0, 0, 1, 1, 0),
    (0, 0, 1, 1, 0, -1, 0, -1, 1),
)
