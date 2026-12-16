"""A packing interval and a distinct interval of forced overlap."""
from itertools import product
from .geometry import (F, ZERO, I, det, require, reject, constants, times, plus,
                      outer, symmetric, mm, tr, mv, eliminate, norm2, scale)
from ellipsoid import dot


# No basis reduction is needed to check these six rows.
BASIS = (
    (0,-1,-1,0,1,0),
    (3,1,-3,3,5,-6),
    (-3,-2,2,-3,-4,7),
    (-1,-1,0,-1,0,3),
    (-5,-3,4,-5,-7,12),
    (11,7,-8,12,16,-27),
)
LAST = (-11,-7,8,-12,-16,27)
SHIFT = (0,1,1,0,-1,0)
H = F(1,64)


def packing(j, phi, basis, expected):
    # If both points are in the cap, the unscaled 5-norm is at most
    # 53/200 and the unscaled last coordinate is at most 3500/64.
    require(2 < F(53,50)**14)
    r2, t = F(53,200)**2, 3500*H
    require(abs(det(basis)) == 1)
    form = plus(times(1/r2, j), 1/(t*t), outer(phi,phi))
    g = symmetric(mm(mm(basis, form), tr(basis)))
    for row in I:
        eliminate(plus(g, F(-1,2), outer(row,row)), ZERO)
    # Hence each coefficient has magnitude <2.
    candidates = []
    for a in product((-1,0,1), repeat=6):
        x = mv(tr(basis), a)
        if x != ZERO and norm2(j,x).l <= r2:
            y = dot(phi,x)
            if y.l <= t and y.h >= -t:
                candidates.append(x)
    require(sorted(candidates) == sorted((expected,scale(-1,expected))))
    norm2(j,expected).inside(F(1708,10000)**2, F(171,1000)**2)
    dot(phi,expected).inside(F(4928,100), F(4929,100))
    cuts = (100,101,103,106)
    for a,b in zip(cuts,cuts[1:]):
        r = F(1708,100*b)
        require(r > F(1,8))
        require(F(4928,100)*F(a,100)**5 >
                3496*H-3327*(r-F(1,8))**2)
    return 3**6, len(candidates)


def overlap(j, phi, shift, bound):
    """Lower bound from two half caps. Only two endpoint tests are needed."""
    lo, hi = F(164,100), F(173,100)
    require(lo**14 < 2**10 and 2**11 < hi**14)
    r, s = F(315,1000), F(3151,10000)
    norm2(j,shift).inside(r*r, s*s)
    dot(phi,shift).inside(F(999,1000), 1)
    # Half separation d, vertical shift t and error in the shear.
    require(F(91,1000) < r/(2*hi) and s/(2*lo) < F(97,1000))
    require(F(999,1000)*lo**5 > 3)
    require(H-F(91,1000)**2 < F(86,1000)**2)
    require(168*86*194 < 3*10**6)
    # A convex upper bound for d+x0 over the entire interval.
    for q in (lo, hi):
        require(s/(2*q) + 2*q*(q**5+3)/(13644*r) < bound)
    # Exact integral of (1/64-z^2)^3 from bound to 1/8.
    require(0 < bound < F(1,8))
    def primitive(z):
        return z*H**3 - z**3*H**2 + 3*z**5*H/5 - z**7/7
    return F(2*55*3491,3)*(primitive(F(1,8))-primitive(bound))


def test():
    j, phi, k = constants()
    words, passes = packing(j, phi, BASIS, LAST)
    bound = F(10742,100000)
    mass = overlap(j, phi, SHIFT, bound)
    require(mass > F(4,10**5))
    require(k.h/2**21-mass < F(282,10000))
    print("[CERTIFIED] packing", words, "tuples,", passes, "signed candidates, all excluded")
    print("[CERTIFIED] overlap bound times 10^9 floored", mass*10**9//1)
    bad = reject(packing, j, phi, (*BASIS[:-1], BASIS[1]), LAST)
    bad += reject(packing, j, phi, BASIS, SHIFT)
    bad += reject(overlap, j, phi, LAST, bound)
    bad += reject(overlap, j, scale(-1,phi), SHIFT, bound)
    bad += reject(overlap, j, phi, SHIFT, F(1074,10000))
    print("[CERTIFIED] rejected", bad)
