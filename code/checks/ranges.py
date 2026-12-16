"""Margins of the separated range and an explicit rounding threshold."""
from formula import (F, HALF, require, raw, vector, phase, parity_costs, zero, bit)
from .projection import D, LO, HI, at, band, horner, numerator, reject
from algebra import BASIS, cut
from .ray import sign_on_interval
from .rigidity import form_cap


def intervals(slack):
    # u,i,j,k in the cut notation, divided by their value of e at the ray.
    boxes = [(250, 260), (16, 18), (46, 49), (155, 159)]
    vs = []
    for i in range(7):
        t = LO+i*(HI-LO)
        coeff = at(D, t)
        h, _, b, _, m, _, _, a, c, _ = cut(t)
        u = b-h
        vs.append(tuple(coeff*z for z in (u, a, c, m+u+a+c, F(1))))
    for j, (lo, hi) in enumerate(boxes):
        for k, v in ((1, lo), (-1, hi)):
            q = [k*(100*x[j]-v*x[4])-slack*x[4] for x in vs]
            sign_on_interval(q, 1)
    # Relative tolerance 1/T in the ten cut coordinates (Section 5).
    # All four numerators move by at most 5/T, the denominator e by 20/T.
    T = 100000
    require(100*5+260*20 < slack*T)
    require(148*(T-20) > 140*T and 149*(T+20) < 150*T)
    lo = band(D, LO, HI)[0]
    require(lo > 0 and all(max(map(abs, band(row, LO, HI))) < 2*lo for row in BASIS))
    # m = k-u-i-j.
    require(159+260+18+49 < 500)


def entry():
    intervals(F(1, 10))
    require(5000*10**6 < 148*10**6*400 and 400**2 < 200000)
    require(50000+4800 < 140000000//100)
    require(2*3000000+1 < 2500**2)
    loss = 10+2*29+15000+8+2*3000000
    require(loss < 6100000 and 20*loss < 140000000)
    require(F(1, 100)+F(1, 100)+F(1, 30) < F(1, 16))
    print("[CERTIFIED] eight degree-six margins, irregular and sorted windows, exchange room")


def threshold():
    lo = band(D, LO, HI)[0]
    hi = band(D, LO, HI)[1]
    for i in range(10):
        a, b = horner(reversed(numerator(i)), LO, HI)
        require(max(abs(a), abs(b)) < 4*lo)
        if i == 1:  # First active coordinate, the displacement at A.
            require(-2*b > hi)
    require(6*4**2 < 10**2)
    require(10**20*4 < 3000**6 and 2**5 < 6**2)
    require(11*18000**5 < 3*10**22)
    require(6*(3*10**22)**2+4*84**2 < 4*10**46)
    require(2*10**23*10**6 < F(148, 1000)*10**72)
    require(max(form_cap(i) for i in (0, 1)) <= 207)
    require(207*(2*10**23)**2+5*10**23+2 < 10**49)
    require(20*2*10**49 < F(14, 100)*10**60)
    require(10**9*(10**49+200000) < 10**60)
    require(10**168 == (10**12)**14)
    print("[CERTIFIED] explicit construction, side at least 10^168, gap at most 10^49 times n^(1/7)")


def parity():
    checks = 0
    for t in range(-8, 8):
        for k in range(-15, 16):
            eta = HALF-t%2+2*k
            actual = sum(bit(t, j, eta)-int(j < t) for j in range(-60, 61))
            require(actual == 0)
            for r in (0, 1):
                cutpoint = t-HALF+(2*r-1)*eta
                require(cutpoint%2 == 1-r)
                require(bit(t, int(cutpoint)-1, eta) and not bit(t, int(cutpoint)+1, eta))
            moment = sum(abs(j+HALF-t) for j in range(-60, 61)
                         if bit(t, j, eta) != int(j < t))
            require(2*moment == eta*eta-F(1, 4))
            checks += 1
    for r in range(1, 24, 2):
        w = (*zero(r), HALF)
        require(vector(r, raw(r, w)) == w)
        require(max(map(abs, parity_costs(phase(raw(r, w))))) <= 2)
    print("[CERTIFIED] parity classes and packed moments", checks, "odd shifts", 12)


def balance():
    checks = 0
    for d in range(-120, 121):
        w, b = 250+d, 250
        m = min((w+b)//2, (w+2*b)//3)
        a, c = max(0, (b-w)//2), max(0, (w-b)//3)
        require(min(w+a-2*c, b-a+c) == m)
        for i in range(81):
            for k in range(61):
                x, y = w+i-2*k, b-i+k
                require(min(x, y) <= m)
                if min(x, y) == m:
                    require(x+y <= 2*m+2)
                checks += 1
    bad = reject(intervals, F(2))
    print("[CERTIFIED] two exchanges", checks, "rejected false ray margin", bad)
