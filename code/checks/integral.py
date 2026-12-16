"""Independent subdivision using both v and v+f intervals."""
from fractions import Fraction as F

DEN = 10**8
P = 42522410
Q = DEN-P
LO, HI = 7112933, 7112934
D = Q-P


def require(test):
    if not test:
        raise ValueError("invalid inequality")


def constants():
    lo, hi = F(P, DEN), F(P+1, DEN)
    l, r = F(LO, DEN), F(HI, DEN)
    q, b = 1-lo, 1-hi
    d, u = q-lo, b-hi
    k0, k1 = b*u*F(1, 2*(2*hi-b)), q*d*F(1, 2*(2*lo-q))
    beta = F(1, 4)-F(hi**2, 4*(1+b))-F(q**2, 4*(1+lo))
    require(beta-k1 > F(7, 1000))
    require(2*k0*lo**2 >= hi*d**2 and 2*k0*lo >= hi*d)
    require(0 < l < r < u < d < lo < hi < b < q < 1)
    require(2*q-2*u < 1 and q < 2*lo and 2*d < b)
    require(-lo+F(1, 1000)+2*d+F((2*d+r), 3) < 0)
    require(-lo+F(1, 1000)+F(2*r, 3) < 0)
    require(2*d+F(2*d, 3) < b)
    print("[CERTIFIED] scalar bounds, tails and parity allowance")


def cap(m, num, den):
    if num <= 0:
        return 0
    if den <= 0:
        return m
    return min(m, -(-num//den))


def b(x, y, lo, hi, price_l, price_h):
    # v = 2x-f. For white use the gap min(-v, (f-v)/2)
    # when positive, and for black use min(v, (v-f)/2).
    vl, vh = 2*x-hi, 2*y-lo
    w = cap(P+1, price_h, min(-vh, lo-y)) if vl < 0 and hi > x else 0
    z = cap(Q, D*vh-price_l, min(vl, x-hi)) if vh > 0 and y > lo else 0
    return max(w, z)


def trial(sign, k, n):
    # Use twice as many horizontal steps per unit as parameter intervals.
    m = 2*n
    if sign > 0:
        a, c = (m, m), (m-4*k-4, m-4*k)
        price = (2*LO*(n-k-1), 2*HI*(n-k))
    else:
        a, c = (4*k-m, 4*k+4-m), (-m, -m)
        price = (0, 0)
    s, t = price
    used = 0
    for direction in (1, -1):
        g = 0
        for i in range(4*m):
            x = i if direction == 1 else -1-i
            value = b(x, x+1, *a, s, t)+b(x, x+1, *c, s, t)-P+DEN//1000
            if x >= max(a[1], 0):
                u = max(0, (D-2)*x-t)
                value -= min(Q-1, 2*u//min(2*x+2, x+1-c[0]))
            # Positive part of the chord is below the chord
            # of the two positive parts.
            used += max(0, g)
            g += value
            used += max(0, g)
            if used > 2*700000*(2*k)**2:
                return False
        if g > 0:
            return False
    return True


def run(sign):
    todo = [(i, 75) for i in range(75)]
    leaves = depth = 0
    while todo:
        k, n = todo.pop()
        if trial(sign, k, n):
            leaves += 1
            depth = max(depth, n)
        else:
            require(n < 9600)
            todo.extend(((2*k, 2*n), (2*k+1, 2*n)))
    print("[CERTIFIED] column integral, sign", sign, "intervals", leaves, "largest denominator", depth)
