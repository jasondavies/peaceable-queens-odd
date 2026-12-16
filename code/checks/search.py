"""Uniform margins for the large-side search and ternary frames."""
from itertools import product
from ellipsoid import (F, solve, scale, mv, plus, times, identity, outer, dot, require,
                       square_root)
from project import (coordinates, LO, HI, D, P, diff, KAP, band, cut, at, pi, EPS, pin,
                     LEFT, matrices)
from .projection import numerator, ACTIVE, reject
from parity import (A, B, M, P_LOW, P_HIGH, cubic, top, THIRD, HALF, definite, frame)
from normal import costs
from algebra import matrix


def isolation():
    d = F(1, 2**196)
    require((10**9*200002)**2 >= 2**95)
    require(at(P, LO+d) < 0 < at(P, HI-d))
    require(pin(96)[0] > LO and pin(96)[1] < HI)
    require(6 < LO < HI < 7)
    for row in (D, diff(P), KAP, *coordinates()):
        require(len(row) <= 7 and max(map(abs, row)) < 10000)
        a, b = band(row, LO, HI)
        require(-10**7 < a <= b < 10**7)
        require(sum(10000*i*7**(i-1) for i in range(1, 7)) < 10**10)
    require(2*10**6 < band(D, LO, HI)[0] < band(D, LO, HI)[1] < 3*10**6)
    require(2*10**5 < band(diff(P), LO, HI)[0] < band(diff(P), LO, HI)[1] < 3*10**5)
    require(10**9 < 2**100 and 20 < 2**96)
    for t in range(14, 23):
        require(scale(at(D, t), pi(cut(t))) == tuple(at(v, t) for v in coordinates()))
    print("[CERTIFIED] dyadic root bounds, six ray numerators, interval widths")


def endpoint(p, h, margin):
    b, diffm = matrices()
    q = times(-1, tuple(row[:6] for row in plus(b, p, diffm)[:6]))
    definite(plus(plus(q, 1, outer(h, h)), -margin, identity(6)))


def main_frame():
    b, diffm = matrices()
    require(max(sum(map(abs, r)) for mat in (b, diffm) for r in mat) <= 20)
    d = band(D, LO, HI)
    f = band(diff(P), LO, HI)
    xi = (square_root(F(d[0], 12*HI*HI*f[1]), 10**16)[0],
          square_root(F(d[1], 12*LO*LO*f[0]), 10**16)[1])
    rounded = (-139513, -209134, -376403, 230435, -419035, -449664)
    h = scale(EPS, rounded)
    for i, v in zip((*ACTIVE, 9), (*h, 0), strict=True):
        values = band(reversed(numerator(i)), LO, HI)
        for u, g, z in product(xi, values, d):
            y = F(u*g, z)
            require(abs(y) < HALF)
            if i < 9:
                require(abs(v-y) < EPS)
    for p in (LEFT, HALF):
        endpoint(p, h, F(4, 10000))
    bad = reject(endpoint, HALF, h, F(6, 10000))
    bad += reject(endpoint, LEFT, (0,)*6, 0)
    require(40 < EPS*2*10**14 and 6*4*EPS < F(1, 10000))
    require(10+6*30000*400 < EPS*10**9*400**2)
    require(2*10**49*10**9+200002*10**9 <= 10**60)
    print("[CERTIFIED] six-dimensional endpoint minors, uniform margin 3/10000, rejected", bad)


def cubic_check(m):
    require(m == plus(A, -1, B))
    for j, mat in enumerate((A, B)):
        require(mat == matrix(lambda x: costs(x)[j], identity(3)))
    for j in range(11):
        p = F(j, 10)
        q = plus(B, p, m)
        e = p*p-7*p-2
        require(64*solve(top(q), (0, 0))[0] == -e)
        require(64*solve(q, (0, 0, 0))[0] == -cubic(p))
        v = (-2*(p-1)*(p+1), (p-2)*(p-1), e)
        g = (p+1, 2-p, 2*p*p-11*p-4)
        require(mv(q, v) == (0, 0, cubic(p)))
        # The vector in the proof is normalized to last coordinate one.
        normalized = scale(F(1, e), v)
        require(mv(q, normalized) == (0, 0, cubic(p)/e))
        require(scale(2, mv(m, v)) == g)
        require(scale(2*e, mv(m, normalized)) == g)
        require(dot(g, v) == 2*(p**4-14*p**3+36*p*p+22*p+7))


def parity_frame():
    cubic_check(M)
    bad = reject(cubic_check, plus(A, 1, B))
    lo, hi = P_LOW, P_HIGH
    require(THIRD < lo < hi < HALF and cubic(lo) > 0 > cubic(hi))
    require(all(cubic(i) != 0 for i in (-1, 1)))
    require(abs(solve(((1, 1, 0), (2, -1, 0), (-4, -11, 2)), (0,)*3)[0]) == 6)
    require(4 < 2+7*lo-hi*hi < 2+7*hi-lo*lo < 5)
    require(7+22*lo+36*lo*lo-14*hi**3 > F(25, 2))
    for p in (THIRD, HALF):
        definite(plus(top(plus(B, p, M)), F(-1, 8), identity(2)))
    require(F(1, 6)*2*F(1, 4)**2*2 < F(1, 8))
    for bits in (1, 12, 128, 500):
        frame(bits)
    bad += reject(definite, plus(B, P_LOW, M))
    print("[CERTIFIED] parity pencil minors, cubic null vector and determinant 6, rejected", bad)
