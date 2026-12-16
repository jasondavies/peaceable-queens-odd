"""The sextic action, covolume and cap volume. Rational arithmetic only."""
from fractions import Fraction as F
from itertools import product

from .transverse import (Box, frame, symmetric, corner, eliminate, mm, tr, times, plus,
                        mv, norm2, outer, identity, solve, scale, require, reject)
from project import matrices
from .projection import MULTIPLY, P, BOXES, at
from parity import root, cubic

I = identity(6)
ZERO = (0,)*6
A = tr(MULTIPLY)
# Column j gives the coefficients, times 16, of an integral matrix polynomial in A.
CHANGE = (
    (1, 0, 0, 0, 0, 0),
    (-1, 2, 0, 0, 0, 0),
    (-2, 0, 4, 0, 0, 0),
    (2, -4, -4, 8, 0, 0),
    (-7, 0, -4, 0, 16, 0),
    (-9, 2, 4, -8, 0, 16),
)
DISCRIMINANT = 8013776885148756838031617425408


def det(a):
    return solve(a, [0]*len(a))[0]


def sextic(poly, a, change):
    """Check irreducibility, the spectrum, self-adjointness and the index divisor."""
    require(poly[0] == 1 and len(poly) == 7)
    for d in range(1, 4):
        for tail in product(range(5), repeat=d):
            # Divide P by the monic polynomial with the given trailing coefficients.
            r = list(poly)
            for i in range(7-d):
                head = r[i]
                for j, b in enumerate((1, *tail)):
                    r[i+j] = (r[i+j]-b*head) % 5
            require(any(r))
    require(len(BOXES) == 6 and all(l < u and at(poly,l)*at(poly,u)<0 for l,u in BOXES))
    require(all(x[1] <= y[0] for x,y in zip(BOXES, BOXES[1:])))
    powers = [I]
    for _ in range(10):
        powers.append(mm(a, powers[-1]))
    acc = times(0, I)
    for c, v in zip(poly[::-1], powers[:7], strict=True):
        acc = plus(acc, c, v)
    require(acc == times(0, I))
    black, diff = matrices()
    b, m = corner(black), times(-1, corner(diff))
    require(det(m) != 0)
    require(mm(tr(a), m) == mm(m, a))
    require(mm(plus(m, -2, b), a) == m)
    for row in tr(change):
        t = times(0, I)
        for c, v in zip(row, powers[:6], strict=True):
            t = plus(t, c, v)
        require(all(n % 16 == 0 for r in t for n in r))
    require(abs(det(change))*1024 == 16**6)
    traces = [sum(v[i][i] for i in range(6)) for v in powers]
    require(det([traces[i:i+6] for i in range(6)]) == DISCRIMINANT)


def atan_inv(n):
    """Bracket atan(1/n) by two successive partial sums."""
    s = sum(F((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(32))
    return Box(s, s+F(1, 65*n**65))


def constants():
    t, _, p, _, v, phi, j, _, qm, c, determinant, *_ = frame()
    require(BOXES[-1][0] <= t.l and t.h <= BOXES[-1][1])
    for sign in (-1, 1):
        eliminate(plus(times(14,c), sign, corner(qm)), (0,)*5)
    low, high = root(160)
    require(cubic(low) > 0 > cubic(high))
    a = (p-Box(low,high)).inv()*6
    b = (F(1,2)-p).inv()*6
    a.inside(3411,3412)
    b.inside(80,81)
    volume = determinant.root()*v[5].inv()
    volume.inside(F(88,1000), F(89,1000))
    # Machin's formula, with an independent check of the tangent identity.
    x = F(1, 5)
    for _ in range(2):
        x = 2*x/(1-x*x)
    require((239*x-1)/(239+x)==1)
    pi = 16*atan_inv(5)-4*atan_inv(239)
    factor = pi*pi*volume.inv()
    require(factor.l > 110)
    k = F(16,105)*factor*(a+b)
    (k*F(1,2**21)).inside(F(282378638641522,10**16), F(282378638641523,10**16))
    require((F(88,1000)*1024)**2 > DISCRIMINANT*F(3,10**14)**2)
    for denominator, h in [(1,F(1,10**5)), (12,F(1,10**7))]:
        require((3500*h)**2*(4*h/5)**5 < (F(3,10**14)/denominator**6)**2)
    return corner(j), phi[:6], k


def test():
    sextic(P, A, CHANGE)
    bad = reject(sextic, (1,0,0,0,0,0,-1), A, CHANGE)
    bad += reject(sextic, P, plus(A, 1, I), CHANGE)
    bad += reject(sextic, P, A, tr(CHANGE))
    _, _, k = constants()
    print("[CERTIFIED] sextic 155 modular divisors, six real roots, index multiple 1024")
    print("[CERTIFIED] product bound 3/10^14, rejected", bad)
    print("[CERTIFIED] K and K/2^21, floors in units of 10^-16")
    print(k.digits(16), (k*F(1,2**21)).digits(16))
