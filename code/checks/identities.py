"""Simultaneous completions and both parity reductions."""
from normal import (F, HALF, UNITS, parameters, add_directions, lift,
                    combine, DIRECTIONS, DIVISORS, LINEAR, dot,
                    forms, pi, ACTIVE, require, costs, preferred, phase, raw, zero)
from .projection import reject, det
from formula import parity_costs
from itertools import combinations_with_replacement
from algebra import matrix, bilinear
from .ray import positive

U4 = tuple(row[:4] for row in UNITS[:4])
U3 = tuple(row[:3] for row in UNITS[:3])


def verify_directions(directions, rows):
    require(len(directions) == len(rows) == 3)
    require(abs(det([*(e[:9] for e in directions), *(UNITS[t][:9] for t in ACTIVE)])) == 1)
    require(all(pi(v) == (0,)*6 and v[-1] == 0 for v in directions))
    require([forms(x) for x in directions] ==
            [(F(-9, 2), F(-9, 2)), (F(-7, 4), 0), (0, -2)])
    for i, x in enumerate(directions):
        require(parameters(x) == tuple(-int(k == i) for k in range(3)))
        for j, v in enumerate(UNITS):
            for score in (0, 1):
                m = bilinear(lambda y: forms(y)[score], x, v)
                require(2*m == (0 if i == 2-score else rows[i][j]))
    require(DIVISORS == (18, 7, 8))


def first():
    verify_directions(DIRECTIONS, LINEAR)
    rows = tuple(zip(*(lift(v[:6], v[6]) for v in UNITS[:7]), strict=True))
    require(max(sum(map(abs, v)) for v in rows) <= 5)
    for v in UNITS:
        u = add_directions(v, parameters(v))
        require(u == lift(pi(v), v[9]) and not any(parameters(u)))
    n = 13
    z = (*zero(n), HALF)
    p = phase(raw(n, z))
    for row, mask in zip(DIRECTIONS, ((1, 1, 1, 1), (1, 0, 1, 1), (1, 1, 0, 0)), strict=True):
        require(phase(raw(n, combine(z, row))) == tuple((-1 if u else 1)*v for u, v in zip(mask, p)))
    bad = 0
    for i in range(3):
        broken = list(LINEAR)
        broken[i] = tuple(x+int(j == i) for j, x in enumerate(broken[i]))
        bad += reject(verify_directions, DIRECTIONS, broken)
        broken = list(DIRECTIONS)
        broken[i] = tuple(2*x for x in broken[i])
        bad += reject(verify_directions, broken, LINEAR)
    print("[CERTIFIED] 60 bilinear entries, unimodular basis, lift norm <= 5, four phases, rejected", bad)


def parity_form(y, p):
    a, b = parity_costs(y)
    return p*(F(3, 4)-a)+(1-p)*(F(5, 8)-b)


def definite(p, margin):
    def f(y):
        return parity_form(y, p)-margin*dot(y, y)
    positive(matrix(f, U4), 4)


def second():
    for a, b in combinations_with_replacement(U4, 2):
        s, l, r, k = v = combine(a, b)
        x = s-l, r, k
        w, z = costs(x)
        require(parity_costs(v) == (F(3, 4)-w, F(5, 8)-z-(s-preferred(x))**2))
    for p in (F(425, 1000), F(426, 1000)):
        definite(p, F(1, 1000))
    definite(HALF, F(1, 20))
    definite(F(847, 2000), F(0))
    bad = reject(definite, F(423, 1000), 0)
    bad += reject(definite, HALF, F(6, 100))
    print("[CERTIFIED] second completion, 16 principal minors, rejected", bad)


def bounds():
    require(5*100000+4 < 600000)
    require(600000*10**5 < F(148, 1000)*10**9*420 and 420**2 < 200000)
    require(100*5+260*20 < F(1, 10)*10**5)
    require(170000+F(54, 1000)*20*600000*400+200000 < 1800*400**2)
    require(1800*1000 < 1400**2)
    require(20*1800 < F(7, 100)*F(14, 100)*10**9)
    print("[CERTIFIED] extension to projected radius 100000, offset bound 1400")
