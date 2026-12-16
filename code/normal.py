"""Reduction of the cut program to two integer lattices."""
from itertools import product

from formula import F, HALF, vector, raw, zero, phase, candidate, sorted_counts, value, require
from algebra import nearest
from ellipsoid import dot, move as shift
from algebra import pi, ACTIVE, KERNEL
from algebra import UNITS, forms, combine


def subtract(a, b):
    return shift(a, -1, b)


def maximum(a):
    return max(map(abs, a))


D0 = tuple(u-v+w for u, v, w in zip(*KERNEL, strict=True))
DIRECTIONS = tuple(row+(0,) for row in (D0, KERNEL[1], KERNEL[2]))
LINEAR = (
    (0, -8, 2, -8, 8, -8, -8, 2, 0, 2),
    (1, -1, 2, -5, 3, -1, -4, -2, 0, 1),
    (2, 8, -4, 4, -7, 6, 3, 1, -1, -2),
)
DIVISORS = (18, 7, 8)


def parameters(z):
    return tuple(F(dot(z, u), v) for u, v in zip(LINEAR, DIVISORS, strict=True))


def add_directions(z, a):
    for x, row in zip(a, DIRECTIONS, strict=True):
        z = shift(z, x, row)
    return z


def insert(x, g):
    require(len(x) == 6)
    z = [F(0)]*9+[F(g)]
    for i, v in zip(ACTIVE, x, strict=True):
        z[i] = F(v)
    return tuple(z)


def lift(x, g=HALF):
    z = insert(x, g)
    return add_directions(z, parameters(z))


def reduced_forms(x, g=HALF):
    return forms(lift(x, g))


def real_counts(n, x):
    w, b = reduced_forms(x)
    return F(7*n*n+2*n+36, 48)+w, F(7*n*n-2*n+30, 48)+b


def round_to(x, start, step=2):
    return start+step*nearest(F(x-start, step))


def branches(n, x):
    """One best integral lift per independent choice of the last two parities."""
    a = zero(n)
    v = subtract(x, pi(a))
    require(all(t%1 == 0 for t in v))
    z = combine((*a, HALF), insert(v, 0))
    s, t, u = parameters(z)
    for j, k in product(range(2), repeat=2):
        w = add_directions(z, (nearest(s), round_to(t, j), round_to(u, k)))
        yield w, phase(raw(n, w))


def shift3(ph):
    s, l, r, k = ph
    return s-l, r, k


def preferred(q):
    x, r, k = q
    return F(2*x+r-k, 4)


def offsets(ph, q):
    require(all((x-y)%2 == 0 for x, y in zip(q, shift3(ph), strict=True)))
    x, r, k = q
    s = round_to(preferred(q), ph[0])
    return s, s-x, r, k


def costs(q):
    x, r, k = q
    a = F(x*x+2*r*r+2*k*k, 4)
    b = F(4*x*x+3*r*r-5*k*k+2*k*r+4*k*x-4*r*x, 16)
    return a, b


def base(n, z):
    w, b = forms(z)
    return F(7*n*n+2*n+36, 48)+w, F(7*n*n-2*n+30, 48)+b


def evaluate(pair, ph, q):
    s, l, r, k = offsets(ph, q)
    a, b = costs(q)
    u, v = pair[0]-a, pair[1]-b-(s-preferred(q))**2
    require(u.denominator == v.denominator == 1)
    return int(u), int(v)


def balance(n, z, q):
    ph = phase(raw(n, z))
    eta = offsets(ph, q)
    w, b = evaluate(base(n, z), ph, q)
    score, cuts, flips = candidate(n, z, eta)
    require(sorted_counts(n, cuts, eta) == (w, b) and value(w, b) == score)
    return score, cuts, eta, flips
