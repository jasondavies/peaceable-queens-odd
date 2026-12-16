"""Rational outer ellipsoid for the six projected cuts."""
from functools import lru_cache
from itertools import product
from ellipsoid import (F, norm2, move, mv, outer, times, plus, scale, solve,
                       points, square_root, identity, require)
from parity import HALF, definite
from normal import pi, reduced_forms, real_counts, zero, nearest
from algebra import matrix
from algebra import D, P, at, diff, cut, LO, HI, band, interpolate

LEFT = F(847, 2000)
EPS = F(1, 10**6)
KAP = (-1, 46, -119, -20, 121, -26, -1)


def mix(pair, p):
    w, b = pair
    return b+p*(w-b)


@lru_cache(maxsize=1)
def coordinates():
    """Numerators D(t)*pi(v(t)) have degree at most six."""
    cols = [scale(at(D, t), pi(cut(t))) for t in range(7, 14)]
    return tuple(tuple(reversed(interpolate(values))) for values in zip(*cols, strict=True))


def sign(k, d, coeff=P):
    """Homogeneous value of a polynomial at (k,d)."""
    u, v = coeff[0], 1
    for c in coeff[1:]:
        v *= d
        u = u*k+c*v
    return u


@lru_cache(maxsize=32)
def pin(bits):
    d = 1 << (bits+100)
    l, r = int(LO*d), int(HI*d)+1
    # Dyadic Newton steps are hints. A sign change certifies the bracket.
    k = l
    for _ in range(bits.bit_length()+2):
        j = k-sign(k, d)//sign(k, d, diff(P))
        if abs(j-k) <= 1:
            if sign(j-2, d) < 0 < sign(j+2, d):
                l, r = j-2, j+2
            break
        if not l <= j <= r:
            break
        k = j
    while r-l > 1:
        k = (l+r)//2
        if sign(k, d) < 0:
            l = k
        else:
            r = k
    a, b = F(l, d), F(r, d)
    require(LO <= a < b <= HI and at(P, a) < 0 < at(P, b))
    lo, hi = band(D, a, b)
    small, large = band(diff(P), a, b)
    u, v = band(KAP, a, b)
    require(min(lo, small, u) > 0)
    ratios = F(lo, 12*b*b*large), F(hi, 12*a*a*small)
    gain = F(u, 2*hi), F(v, 2*lo)
    return a, b, ratios, gain


def start(n):
    """Return floor of a lower endpoint for T, a centre and an approximate price."""
    bits = n.bit_length()
    a, b, (l, r), (k, h) = pin(bits)
    m = 1 << bits
    u, v = square_root(l*n, m)[0], square_root(r*n, m)[1]
    main = F(7*n*n, 48)
    low, high = main-F(n, 24*a)-h*v, main-F(n, 24*b)-k*u
    require(0 < high-low < 1)
    den = band(D, a, b)
    centre = []
    for row in coordinates():
        values = [F(x*y, z) for x, y, z in product((u, v), band(row, a, b), den)]
        c = nearest(values[0])
        require(max(abs(c-t) for t in values) < 1)
        centre.append(c)
    pl, pr = F(a-1, 2*a), F(b-1, 2*b)
    d = 1 << ((bits+3)//2)
    p = F(nearest(pl*d), d)
    require(max(abs(pl-p), abs(pr-p))**2*n <= 1)
    require(LEFT+EPS < p < HALF-EPS)
    return low//1, tuple(centre), p


@lru_cache(maxsize=1)
def matrices():
    """Black and difference matrices on (x,g) with off-diagonal entries halved."""
    def component(i):
        return matrix(lambda v: reduced_forms(v[:6], v[6])[i], identity(7))
    b = component(1)
    return b, plus(component(0), -1, b)


def data(n, x, p):
    """Linear and quadratic parts around x. The balanced variable is d+h.u."""
    real = real_counts(n, x)
    d = real[0]-real[1]
    b, diffm = matrices()
    at0 = (*x, HALF)
    h = scale(2, mv(diffm, at0)[:6])
    require(max(map(abs, h))**2 <= n and d*d <= 100*n)
    lin = move(scale(2, mv(plus(b, p, diffm), at0)[:6]), F(-2*d, n), h)
    val = mix(real, p)-F(d*d, n)
    squares = []
    for k in (LEFT, HALF, p):
        g = tuple(row[:6] for row in plus(b, k, diffm)[:6])
        q = plus(times(-1, g), F(1, n), outer(h, h))
        definite(q)
        c = solve(q, scale(HALF, lin))[1]
        squares.append((q, c, val+norm2(q, c)))
    return d, h, tuple(squares)


def cover(n, p, coeff, goal):
    d, h, ((_, _, a), (_, _, b), (q, c, v)) = coeff
    up = max(1, 1+F(a-goal, p-LEFT-EPS)//1)
    down = max(1, 1+F(b-goal, HALF-p-EPS)//1)
    bound = v-goal+F(max(up, down)**2, n)
    if bound < 0:
        return None
    radius = 1+bound//1
    mid, width = HALF*(up-down)-d, HALF*(up+down)
    # Intersection of a quadratic ball and one slab, enclosed by a single ellipsoid.
    weight = F(radius, width*width)
    gram = plus(q, weight, outer(h, h))
    centre = solve(gram, move(mv(q, c), weight*mid, h))[1]
    return gram, centre, 2*radius


def projections(n, x0, p, coeff, goal, u, stats):
    require(n >= (10**9*u)**2 and u >= 200000)
    body = cover(n, p, coeff, goal)
    if body is None:
        return
    offset = tuple(t%1 for t in pi(zero(n)))
    for w in points(*body, offset):
        stats["six_points"] += 1
        if max(map(abs, w))**2 > 30000**2*u:
            continue
        x = move(x0, 1, w)
        real = real_counts(n, x)
        top = min(mix(real, LEFT), mix(real, HALF))//1
        if top >= goal:
            yield top, x


def seventh(n):
    require(n > 0)
    a, b = 0, 1 << ((n.bit_length()+6)//7)
    while b-a > 1:
        c = (a+b)//2
        if c**7 <= n:
            a = c
        else:
            b = c
    require(a**7 <= n < (a+1)**7)
    return a
