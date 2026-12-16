"""Finite checks of the central comparisons on the two parity classes."""
from fractions import Fraction as F
from itertools import product
from random import Random
from .integral import require, DEN, P, Q, LO, HI


def pos(x):
    return max(x, 0)


def profile(v, f):
    return pos(-v), pos(v), pos(-F(f+v, 2)), pos(F(f+v, 2))


def weight(p, lam, v, f):
    r, R, s, S = profile(v, f)
    if r > s:
        return min(p, F(lam, r-s))
    if R > S:
        return min(1-p, F(pos((1-2*p)*v-lam), R-S))
    return 0


def coeff(p, lam, v, f, high, low):
    a = 1-p
    if v > max(high, 0):
        a -= weight(p, lam, v, low)
    return a, weight(p, lam, v, f)


def compare(p, q, f, lam, v, a, b, hr, hs):
    r, R, s, S = profile(v, f)
    cost = p*v+lam
    h = max(p*min(r, s)+cost, q*min(R, S))
    w = p*min(r+hr, s+hs)+cost
    z = q*min(R+hr, S+hs)
    require(max(w, z) <= h+a*hr+b*hs)


def variation(data):
    require(data[0]+sum(pos(y-x) for x, y in zip(data, data[1:])) <= 1)


def lines():
    seen = 0
    for P0, beta in product((P, P+1), (LO, HI)):
        p = F(P0, DEN)
        q = 1-p
        for u in range(-7, 8, 2):
            for t in range(-6, 7, 2):
                f, g = max(u, t), min(u, t)
                lam = F(beta*pos(f+g), 2*DEN)
                for w in (f, g):
                    A, B = [], []
                    for j in range(-42, 43):
                        v = F(j, 3)
                        a, b = coeff(p, lam, v, w, f, g)
                        require(a >= 0 and b >= 0 and a+b >= q)
                        A.append(a)
                        B.append(b)
                        r, R, s, S = profile(v, w)
                        gap = abs(r-s)+abs(R-S)
                        for hr, hs in ((gap, 0), (0, gap), (1, 1)):
                            compare(p, q, w, lam, v, a, b, hr, hs)
                            seen += 1
                    variation(A)
                    variation(B)
    print("[TEST] perturbed pointwise tests", seen)


def edits(key, points, rng):
    out = {x: key(x) for x in points}
    white = [x for x in points if out[x]]
    black = [x for x in points if not out[x]]
    k = rng.randrange(min(len(white), len(black))+1)
    for x in rng.sample(white, k)+rng.sample(black, k):
        out[x] = not out[x]
    return lambda x: out.get(x, key(x))


def actual(rng):
    p = F(P, DEN)
    q = 1-p
    f = (2*rng.randrange(-3, 4), 1+2*rng.randrange(-3, 3))
    lam = F(LO*pos(sum(f)), 2*DEN)
    r0 = lambda y: y < 0
    c0 = lambda x: x > 0
    s0 = lambda t: t < -f[1-t%2]
    axis = range(-17, 18, 2)
    sums = range(-9, 10)
    r = edits(r0, axis, rng)
    c = edits(c0, axis, rng)
    phase = [edits(s0, list(range(-8-j, 9+j, 2)), rng) for j in range(2)]
    s = lambda t: phase[t%2](t)
    m = sum(F(abs(y), 2) for y in axis if r(y) != r0(y))
    n = sum(F(abs(t+f[1-t%2]), 2) for t in sums if s(t) != s0(t))
    old, new = 0, 0
    for v in range(-36, 37):
        e = f[v%2]
        a, b = coeff(p, lam, v, e, max(f), min(f))
        u1, u2, z1, z2, t1, t2 = 0, 0, 0, 0, 0, 0
        for x in range(-103, 104, 2):  # x and y in half-cell units
            y, t = x+2*v, x+v
            if c(x):
                u1 += r(y)
                u2 += s(t)
                t1 += r0(y)
                t2 += s0(t)
            else:
                z1 += int(not r(y))
                z2 += int(not s(t))
        A, B, L, R = profile(v, e)
        require(u1-A == z1-B >= 0 and u2-L == z2-R >= 0)
        old += a*(u1-A)+b*(u2-L)
        new += a*(t1-A)+b*(t2-L)
    require(old-new <= m+n)


def reject(f, *x):
    try:
        f(*x)
    except ValueError:
        return 1
    raise AssertionError("false inequality accepted")


def main():
    q = F(Q, DEN)
    p = 1-q
    count = reject(variation, [0, p, 0, q, 0, F(1, 100)])
    count += reject(compare, p, q, 8, 1, -1, q, 0, 0, 1)
    count += reject(compare, p, q, 8, 0, 9, q, 0, 0, F(1, 2))
    print("[TEST] rejected", count, "invalid local bounds")
    rng = Random(748)
    for _ in range(120):
        actual(rng)
    print("[TEST] lattice pairs and packing tests", 120*73)
    lines()
