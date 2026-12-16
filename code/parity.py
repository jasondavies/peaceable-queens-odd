"""Ternary lattice for the parity offsets."""
from functools import lru_cache
from math import isqrt
from ellipsoid import (F, dot, norm2, mv, outer, times, plus, scale, solve, points,
                       square_root, identity, lower, integer_form, require)
from normal import evaluate, shift3, value

A = times(F(1, 16), ((4, 0, 0), (0, 8, 0), (0, 0, 8)))
B = times(F(1, 16), ((4, -2, 2), (-2, 3, 1), (2, 1, -5)))
M = plus(A, -1, B)
THIRD = F(1, 3)
HALF = F(1, 2)
P_LOW = F(42346, 100000)
P_HIGH = F(42347, 100000)


def cubic(p):
    return p**3-6*p*p+1


@lru_cache(maxsize=64)
def root(bits):
    a, b = P_LOW, P_HIGH
    for _ in range(bits):
        t = (a+b)*HALF
        if cubic(t) > 0:
            a = t
        else:
            b = t
    require(cubic(a) > 0 > cubic(b))
    return a, b


def top(q):
    return tuple(r[:2] for r in q[:2])


def definite(q):
    _, m = integer_form(q)
    lower(m, identity(len(q)))


@lru_cache(maxsize=64)
def frame(bits):
    p = root(bits)[1]
    q = plus(B, p, M)
    definite(q)
    c = top(q)
    v = (*solve(c, scale(-1, q[-1][:2]))[1], 1)
    g = mv(M, v)
    a = dot(g, v)
    require(a > 0)
    t = plus(top(M), F(-1, a), outer(g[:2], g[:2]))
    for k in (THIRD, HALF):
        definite(plus(c, k-p, t))
    # z=(x_1-v_1*x_3,x_2-v_2*x_3), ell=(g.x)/a
    columns = ((1, 0), (0, 1), (-v[0], -v[1]))
    mass = tuple(tuple(dot(mv(c, col), other) for other in columns) for col in columns)
    return p, v, a, scale(F(1, a), g), mass


def lenses(pair, ph, goal, bits):
    w, b = pair
    diff = w-b
    require(diff > 0)
    p, v, a, form, mass = frame(bits)
    slack = b+p*diff-goal
    if slack <= 0:
        return
    low = max(0, F(diff-F(slack, p-THIRD), a))
    high = F(diff+F(slack, HALF-p), a)
    # Enclose the square roots to within 2^(-bits).
    u = square_root(low, 1 << bits)[0]
    r = square_root(high, 1 << bits)[1]
    if u:
        width = HALF*(r-u)
        centres = (HALF*(r+u), -HALF*(r+u))
    else:
        width = r
        centres = (0,)
    ell = plus(times(F(1, slack), mass), F(1, width*width), outer(form, form))
    for centre in centres:
        yield from points(ell, scale(centre, v), 2, shift3(ph), 2)


def search(pair, ph, goal, stats):
    """Return the exact best (score, y) above or at goal, or None."""
    w, b = pair
    diff = w-b
    if diff <= 0:
        p = HALF
        y = shift3(ph)
        seed = value(*evaluate(pair, ph, y))
        threshold = max(goal, seed)
        cap = b+p*diff
        if cap < threshold:
            return None
        q = plus(B, p, M)
        stats["ternary_passes"] += 1
        best = None
        for z in points(q, (0, 0, 0), cap-threshold, y, 2):
            stats["ternary_points"] += 1
            m = value(*evaluate(pair, ph, z))
            if m >= threshold and (best is None or m > best[0]):
                best = m, z
        return best

    size = 1+(diff//1)
    bits = size.bit_length()
    p = root(bits)[1]
    cap = (b+p*diff)//1
    if cap < goal:
        return None
    width = 1+isqrt(isqrt(size))//16
    while True:
        threshold = max(goal, cap-width)
        stats["ternary_passes"] += 1
        best = None
        for z in lenses(pair, ph, threshold, bits):
            stats["ternary_points"] += 1
            m = value(*evaluate(pair, ph, z))
            if m >= threshold and (best is None or m > best[0]):
                best = m, z
        if best is not None or threshold == goal:
            return best
        width *= 2
