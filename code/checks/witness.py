"""Explicit sides realizing the top constant to high precision."""
from itertools import product
from .transverse import (F, Box, frame, move, scale, tr, solve, mv,
                        identity, outer, plus, congruence, require, reject)
from .labels import BASIS, LATTICE, pi, raw, leader, eta_bit, triple, winner, ENDPOINTS, DEN
from ellipsoid import reduce_basis, integer_form, square_root
from project import pin, coordinates, D, at
from formula import candidate, sorted_counts
from count import verify
from normal import nearest


def rounding(power):
    # Find examples. Only the directly checked results of this step matter.
    d = 10**(power+power//5+10)
    t, _, (v, _), _ = pin(d.bit_length())
    xi = square_root(v, d)[0]
    q = tuple(F(xi*at(row, t)*d//at(D, t), d) for row in coordinates())
    u = tuple(F(x.digits(70), 10**70) for x in frame()[11])
    x = 10**power
    target = move((*u, 0), x, q)
    f = (*scale(F(1, q[5]), q[:5]), 0)
    a = plus(identity(6), -1, outer(f, identity(6)[-1]))
    e = 10**(power+power//5-2)
    a = a[:5]+(scale(F(1, e), a[-1]),)
    g = congruence(identity(6), tr(a))
    _, m = integer_form(congruence(g, LATTICE))
    rows, _, _ = reduce_basis(m)
    b = tuple(mv(tr(LATTICE), row) for row in rows)
    zrows = tuple(mv(tr(BASIS), row) for row in rows)
    return target, tr(b), tr(zrows)


def tune(r, pattern, state):
    v, eta = pattern
    s, _, h, _ = map(eta_bit, scale(2, eta))
    z = leader(r, v, s, h)
    target, b, rows = state
    _, coeff = solve(b, move(target, -1, pi(z)))
    t = tuple(map(nearest, coeff))
    z = move(z, 1, mv(rows, t))
    require(triple(z) == v)
    w, k = sorted_counts(r, raw(r, z), eta)
    n = r+12*(k-w)
    return n, z, eta


def difference(n, a):
    # Direct target evaluation, avoiding cancellation in the completed forms.
    l, r, (u, v), (c, d) = pin(4*n.bit_length())
    lo, hi = square_root(u*n, 10**100)[0], square_root(v*n, 10**100)[1]
    y = F(7*n*n, 48)-a
    return Box(y-F(n, 24*l)-d*hi, y-F(n, 24*r)-c*lo)+frame()[-1]


def check(r, n, z, eta):
    require(n%12 == r and n > 4*10**28)
    a, cuts, flips = candidate(n, z, eta)
    require(not flips and sorted_counts(n, cuts, eta) == (a, a))
    require(verify(n, (a, cuts, eta, flips)) == (a, a))
    err = difference(n, a)
    err.inside(0, F(1, 32))
    require(a+1 > a+err.h+F(5, 2*10**14))
    return a, err


def shifts():
    """For each shift, certify the floor and surplus bounds uniformly in p."""
    gaps = (0, 1, 0, 1, 0, 1, 2, 0, 1)
    for j, surplus in zip(range(-4, 5), gaps, strict=True):
        require(surplus == ((-j) % 2 if j <= 0 else j % 3))
        for end in ENDPOINTS:
            p = F(end, DEN)
            cost = j*p-min(j//2, j//3)
            require(cost+F(1, 32)+F(1, 1000) < min(1, (surplus+1)*p))
    # Test the actual counts and exchanges on a large near-peak board.
    n, z, eta = tune(1, winner(1, 1, 1), rounding(15))
    a, _ = check(1, n, z, eta)
    for j, surplus in zip(range(-4, 5), gaps, strict=True):
        m = n+12*j
        u, cuts, flips = candidate(m, z, eta)
        w, b = sorted_counts(m, cuts, eta)
        require(w-b == j)
        require(48*(u-a-min(j//2, j//3)) == 7*(m*m-n*n)-24*j)
        x, y = verify(m, (u, cuts, eta, flips))
        require(x+y == 2*u+surplus)
    print("[CERTIFIED] nine shifts of a near-peak side, surplus", *gaps)


def backward():
    """Check the two phases and the transition to the alternating earlier values."""
    from solve import optimum
    from project import seventh
    from formula import parity_costs

    for p in ENDPOINTS:
        require((F(1, 2)-F(p, DEN))*7-F(1, 2) < F(7, 200))
    require(2*(F(1,72))+F(1,28)+F(13,2)-F(19,4) < 2)
    require(F(3,10**19)**7*2 < F(1,10**18)**7)
    state = rounding(105)
    samples = 0
    for i, pat in enumerate(product((-1, 1), repeat=3)):
        r = 1+2*(i%6)
        n, z, eta = tune(r, winner(*pat), state)
        a, _ = check(r, n, z, eta)
        require(n >= 10**168)
        limit = seventh(n)//10**19
        require(limit >= 9*10**10)
        alt = (*eta[:3], eta[3]+2*pat[2])
        w, b = parity_costs(eta)
        require(parity_costs(alt) == (w+5, b-4))
        require(sorted_counts(n, raw(n, z), alt) == (a+5, a-4))
        for j in (*range(11), limit-1, limit):
            m = n-12*j
            t = 2*a+F(7*(m*m-n*n), 24)
            require(t%2 == j%2)
            expected = (t+int(j >= 8))//2
            surplus = 2 if j == 7 else (j+int(j >= 8))%2
            y = alt if j >= 7 else eta
            score, cuts, flips = candidate(m, z, y)
            require(score == expected)
            u, v = verify(m, (score, cuts, y, flips))
            require(u+v == 2*score+surplus)
            if i == 0 or j in (7, 8, limit):
                require(optimum(m)[0] == score)
                samples += 1
    print("[CERTIFIED] earlier sides, eight winning phases, 104 recounts, exact searches", samples)


def examples(full):
    bad = 0
    for power in ((15, 50) if full else (30,)):
        state = rounding(power)
        gaps = []
        for r in range(1, 12, 2):
            records = []
            for pat in product((-1, 1), repeat=3):
                n, z, eta = tune(r, winner(*pat), state)
                require(7*10**(2*power) < 10*n < 14*10**(2*power))
                a, gap = check(r, n, z, eta)
                records.append((gap.h, n, z, eta, a, gap))
            _, n, z, eta, a, gap = min(records)
            bad += reject(check, r, n+12, z, eta)
            bad += reject(check, r, n, z, scale(-1, eta))
            require(gap.h < F(1000, 10**(2*power//5)))
            gaps.append(gap.digits(2*power//5+3))
        print("[TEST] peaks near 10^"+str(2*power), "floor of D times 10^"+str(2*power//5+3),
              "by residue", *gaps)
    print("[CERTIFIED] all eight patterns per residue independently recounted, rejected", bad)
