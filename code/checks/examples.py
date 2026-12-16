"""Tuned examples, independent interval and quadrant calculations."""
from functools import lru_cache
from math import isqrt
from .projection import (F, require, reject, refine, LO, HI, D, diff, P, at, zero,
                         numerator, band, cut)
from ellipsoid import dot
from algebra import nearest
from count import quadrant
from formula import raw


def white(cuts):
    h, a, b, c, s, *diags = cuts
    total = 0
    for x, sx in ((0, 1), (a, -1), (b, 1), (c, -1)):
        for y, sy in ((0, 1), (h, -1)):
            for j, v in enumerate(diags):
                total += sx*sy*(-1)**j*quadrant(s-1-x-y, v-1+x-y)
    return total


def rotate(n, cuts):
    h, a, b, c, s, *diags = cuts
    return (n-h, n-c, n-b, n-a, 2*n-1-s, *(1-v for v in reversed(diags)))


def counts(n, cuts):
    return white(cuts), white(rotate(n, cuts))


def arithmetic(cuts):
    h, a, b, c, s, *ds = cuts
    result = 0
    for x, sign in ((0, 1), (a, -1), (b, 1), (c, -1)):
        for y in (0, h):
            for k, d in enumerate(ds):
                t, v = s-1-x-y, d-1+x-y
                z = min(t, v)
                low, high = max(0, v+1), (t+v)//2
                count = max(0, z+1)*(2*t+2-z)//2+max(0, high-low+1)*(t+v+1-low-high)
                result += sign*(-1)**(k+int(y>0))*count
    return result


@lru_cache(None)
def scale(places):
    require(1 <= places <= 800)
    a, b = refine(LO, HI, F(1, 10**(places+20)))
    lo, hi = band(D, a, b)
    l, r = band(diff(P), a, b)
    require(lo > 0 and l > 0)
    xi2lo = F(lo, 12*b*b*r)
    xi2hi = F(hi, 12*a*a*l)
    k = (-1, 46, -119, -20, 121, -26, -1)
    small, large = band(k, a, b)
    require(0 < small <= large)
    return a, b, xi2lo, xi2hi, F(small, 2*hi), F(large, 2*lo)


def sqrt_interval(s, m):
    root = isqrt((m*m*s.numerator)//s.denominator)
    return F(root, m), F(root+1, m)


def target(n):
    """A rational enclosure for T(n)."""
    digits = len(str(n))
    a, b, t, u, k, h = scale(digits)
    m = 10**digits
    low, _ = sqrt_interval(t*n, m)
    _, high = sqrt_interval(u*n, m)
    main = F(7*n*n, 48)
    lo, hi = main-F(n, 24*a)-h*high, main-F(n, 24*b)-k*low
    require(0 < hi-lo < F(1, 10**8))
    return lo, hi


def actual(n, z):
    require(len(z) == 10 and z[-1] == F(1, 2))
    integers = tuple(v-w for v, w in zip(z[:9], zero(n), strict=True))
    require(all(t.denominator == 1 for t in integers))
    cuts = raw(n, z)
    h, a, b, c, s, l, i, j, k, r = cuts
    require(0 < h < n and 0 < a < b < c < n and 0 < s < 2*n)
    require(-n < l < i < j < k < r < n)
    w, b = counts(n, cuts)
    require(w == arithmetic(cuts) and b == arithmetic(rotate(n, cuts)))
    return cuts, w, b


@lru_cache(None)
def direction(places):
    a, _, t, _, _, _ = scale(places)
    d = at(D, a)
    g = tuple(F(at(reversed(numerator(i)), a), d) for i in range(10))
    return cut(a), t, g


def tune(seed, residue):
    require(1 <= residue <= 11 and residue%2 == 1 and seed >= 10**10)
    places = len(str(seed))
    v, t, g = direction(places)
    y, _ = sqrt_interval(t*seed, 10**places)
    z = tuple(nearest(q*y-u)+u for q, u in zip(v[:9], zero(residue), strict=True))+(F(1, 2),)
    centre = 36*t*dot(g, z)**2
    n = 12*nearest(F(centre-residue, 12))+residue
    require(n > 0 and n%12 == residue)
    return n, z
