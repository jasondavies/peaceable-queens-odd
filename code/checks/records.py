"""Second upper bounds at the two published sides by Cartesian products.

No recursive enumeration, pass logic, projected cover or parity search is used.
An integer basis is only a suggestion. Its integral dual is checked afresh.
"""
from functools import lru_cache
from itertools import product
from math import isqrt
from pathlib import Path

from algebra import D, F, band, nearest, pi
from count import verify
from ellipsoid import (dot, identity, integer_form, move, mv, norm2, precondition,
                       reduce_basis, require, scale, solve, tr)
from formula import HALF, candidate, phase, raw, sorted_counts, vector, zero
from normal import base, branches, costs, parameters, real_counts
from parity import root
from project import coordinates
from .examples import scale as enclose, sqrt_interval, target


def minimum(f, n):
    """Recover a positive definite quadratic from its values on a determining set."""
    unit = identity(n)
    c = f((0,)*n)
    linear = tuple((f(u)-f(scale(-1, u)))*HALF for u in unit)
    values = [f(u) for u in unit]
    g = tuple(tuple((f(move(u, 1, v))+c-values[i]-values[j])*HALF
                    for j, v in enumerate(unit)) for i, u in enumerate(unit))
    for i in range(1, n+1):
        require(solve([row[:i] for row in g[:i]], [0]*i)[0] > 0)
    centre = solve(g, scale(-HALF, linear))[1]
    require(f(centre) == c-norm2(g, centre))
    return f(centre), g, centre


def box(f, offset, stride, stats):
    """A Cartesian product containing f <= 2. Test the whole box, including corners."""
    n = len(offset)
    c, g, centre = minimum(f, n)
    require(c <= 2)
    q, gram = integer_form(g)
    rows = reduce_basis(gram, precondition(gram, q))[0]
    require(len(rows) == n and all(type(x) is int for row in rows for x in row))
    intervals = []
    for e in identity(n):
        v = solve(rows, e)[1]
        require(all(x.denominator == 1 for x in v) and mv(rows, v) == e)
        t = dot(v, move(centre, -1, offset))/stride
        r2 = (2-c)*dot(v, solve(g, v)[1])/stride**2
        a, b = t.numerator, t.denominator
        k = isqrt((b*b*r2)//1)
        intervals.append(range(-((k-a)//b), (a+k)//b+1))
    columns = tr(rows)
    for j in product(*intervals):
        stats[n] += 1
        yield move(offset, stride, mv(columns, j))


def projections(n, goal, stats):
    """Reconstruct the outer quadratic directly from the two real counts."""
    left_t, right_t, small, large, _, _ = enclose(len(str(n)))
    y = sqrt_interval(small*n, 10**240)[0], sqrt_interval(large*n, 10**240)[1]
    p = F(nearest((1-1/left_t)*2**383), 2**384)
    for t in (left_t, right_t):
        require(n*(p-(1-1/t)/2)**2 < 1)
    x0 = []
    for row in coordinates():
        r = [x*b/d for x, b, d in product(y, band(row, left_t, right_t),
                                         band(D, left_t, right_t))]
        x0.append(nearest(r[0]))
        require(all(abs(x-x0[-1]) < 1 for x in r))
    eps, left = F(1, 10**6), F(847, 2000)
    _, high = target(n)
    h = high-goal
    require(0 < h and n >= (10**9*(h+200000))**2)

    require(left+eps < p < HALF-eps)

    @lru_cache(None)
    def scores(u):
        return real_counts(n, move(x0, 1, u))

    def price(k, u):
        w, b = scores(u)
        return b+k*(w-b)

    def diff(u):
        w, b = scores(u)
        return w-b

    d = diff((0,)*6)
    a = tuple((diff(v)-diff(scale(-1, v)))*HALF for v in identity(6))
    require(d*d <= 100*n and max(map(abs, a))**2 <= n)

    def s(u):
        return d+dot(a, u)

    def loss(k, u):
        return -price(k, u)+(k-p)*s(u)+F(s(u)**2, n)

    # The minimum of loss(k,.) is -C_k in Section 7.
    l, r, m = (minimum(lambda u: loss(k, u), 6)[0] for k in (left, HALF, p))
    up = (-l-goal)/(p-left-eps)
    down = (-r-goal)/(HALF-p-eps)
    bound = -m-goal+max(up, down)**2/n
    require(min(up, down, bound) > 0)

    def body(u):
        return (loss(p, u)-m)/bound+((2*s(u)-up+down)/(up+down))**2

    for u in box(body, tuple(x%1 for x in pi(zero(n))), 1, stats):
        if min(price(left, u), price(HALF, u)) >= goal:
            stats[0] += 1
            yield move(x0, 1, u)


class Attained(Exception):
    """Both defining inequalities hold at this lift and these offsets."""


def ternary(n, goal, z, stats):
    """Enclose both signs separately, then test the two adjacent roundings."""
    w, b = base(n, z)
    d = w-b
    p = root(192)[1]
    require(F(42346, 10**5) < p < F(42347, 10**5) and p**3-6*p*p+1 < 0)
    slack = b+p*d-goal
    require(d > 0 and slack > 0)
    e = p*p-7*p-2
    v = (-2*(p-1)*(p+1)/e, (p-2)*(p-1)/e, 1)
    g = scale(F(1, 2*e), (p+1, 2-p, 2*p*p-11*p-4))
    a = dot(v, g)
    scale0 = 2**192

    def floor_root(q):
        return F(isqrt((q*scale0**2)//1), scale0)

    require(a > 0 and d > slack/(p-F(1, 3)))
    lo = floor_root((d-slack/(p-F(1, 3)))/a)
    hi = floor_root((d+slack/(HALF-p))/a)+F(1, scale0)
    require(0 < lo < hi)
    cuts = raw(n, z)
    s0, l0, r0, k0 = phase(cuts)
    for sign in (-1, 1):
        def lens(y):
            u, t = costs(move(y, -y[2], v))
            return (p*u+(1-p)*t)/slack+((2*dot(g, y)/a-sign*(hi+lo))/(hi-lo))**2

        for x, r, k in box(lens, (s0-l0, r0, k0), 2, stats):
            j = ((2*x+r-k)/4-s0)//2
            for s in (s0+2*j, s0+2*j+2):
                w0, b0 = sorted_counts(n, cuts, (s, s-x, r, k))
                if w0+b0 >= 2*goal and w0+2*b0 >= 3*goal:
                    raise Attained(goal)
                stats[1] += 1


def upper(n, goal):
    stats = {6: 0, 3: 0, 0: 0, 1: 0}
    for x in projections(n, goal, stats):
        labels = set()
        for z, _ in branches(n, x):
            require(pi(z) == x and vector(n, raw(n, z)) == z)
            s, t, u = parameters(z)
            require(abs(s) <= HALF and max(abs(t), abs(u)) <= 1)
            # h+r and h+j change by t₂ and t₃ in the kernel basis.
            labels.add(((z[6]+z[0])%2, (z[8]+z[0])%2))
            ternary(n, goal, z, stats)
        require(len(labels) == 4)
    return stats


def test(full):
    lines = Path(__file__).resolve().parents[1].joinpath('answers.txt').read_text().splitlines()
    require(len(lines) == 14)
    for power, idx in ((30, 0), (210, 7)):
        n, a = (int(x.split()[-1]) for x in lines[idx:idx+2])
        require(n == 10**power+1)
        cuts = tuple(map(int, lines[idx+2].split()[-10:]))
        eta = tuple(map(F, lines[idx+3].split()[-4:]))
        flips = tuple(map(int, lines[idx+4].split()[-2:]))
        require(candidate(n, vector(n, cuts), eta) == (a, cuts, flips))
        verify(n, (a, cuts, eta, flips))
        loss = int(lines[idx+5].split()[-3])
        lo, hi = target(n)
        require(loss <= lo-a < hi-a < loss+2)
        stats = upper(n, a+1)
        cubes, triples = (1152, 0) if power == 30 else (216, 16)
        require(stats == {6: cubes, 3: triples, 0: 1, 1: 2*triples})
        print("[CERTIFIED] 10^"+str(power)+"+1", "upper by direct boxes",
              stats[6], "tuples,", stats[0], "projections,", stats[3],
              "triples,", stats[1], "roundings")
        if full:
            # Negative control. Reject the false upper bound a-1 by finding
            # a score of at least a. No other kind of failure is accepted.
            try:
                upper(n, a)
            except Attained:
                print("[TEST] direct boxes reject a(n)-1 as an upper bound")
            else:
                raise AssertionError("missed the true optimum")
