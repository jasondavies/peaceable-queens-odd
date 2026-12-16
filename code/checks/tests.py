"""Independent finite sets, search comparisons and constructive checks."""
from collections import Counter
from itertools import product
from math import isqrt
from random import Random
from ellipsoid import (F, require, identity, points, norm2, solve, move, scale, mv, tr,
                       plus, outer, validate, integer_form, consecutive, reduce_basis)
from parity import search
from normal import (pi, base, evaluate, value, branches, shift3, phase,
                    real_counts)
from project import (HALF, LEFT, mix, start, seventh, data, cover, projections)
from solve import optimum
from count import verify, queen, rectangle
from formula import line_colours, sorted_counts, exchange
from .projection import reject
from .examples import tune, actual, target

SEED = 10**210


def tiny_lattices(deep):
    rng = Random(814822)
    total, checks = 0, 0
    for n in range(1, 7):
        for trial in range(8 if deep else 2):
            def jitter():
                return tuple(rng.randrange(-2, 3) for _ in range(n))
            shift = scale(F(1, 3), jitter())
            step_size = trial%2+1
            centre = scale(F(1, 2), jitter())
            square = F(rng.randrange(12), 4)
            a = identity(n)
            for _ in range(n):
                t = jitter()
                a = plus(a, F(1, 4), outer(t, t))
            # The dual lower bound here is simply a >= I.
            domains = [tuple(v+k*step_size for k in range(-5, 6)
                             if (v+k*step_size-c)**2 <= square)
                       for v, c in zip(shift, centre, strict=True)]
            expected = {x for x in product(*domains)
                        if norm2(a, move(x, -1, centre)) <= square}
            got = list(points(a, centre, square, shift, step_size))
            require(set(got) == expected and len(got) == len(expected))
            total += len(got)
            checks += 1
            # Repeat after a large shear. This also tests the starting basis.
            if n > 1:
                b = list(identity(n))
                b[0] = move(b[0], 10**(60+n), b[-1])
                transformed = tuple(tuple(mv(a, x)[i] for i in range(n)) for x in b)
                gram = tuple(mv(b, r) for r in transformed)
                to = lambda x: solve(tr(b), x)[1]
                got = list(points(gram, to(centre), square, to(shift), step_size))
                require(set(map(to, expected)) == set(got) and len(got) == len(expected))
                checks += 1
    for v, d, r in product(range(-7, 8), range(1, 5), range(12)):
        expected = {x for x in range(-12, 13) if (x*d-v)**2 <= r}
        got = list(consecutive(v, d, r))
        require(set(got) == expected and len(got) == len(expected))
    a = ((11, -10), (-10, 10))
    require(len(reduce_basis(a)[0]) == 2)
    bad = reject(validate, a, identity(2))
    bad += reject(validate, a, ((1, 1), (1, 1)))
    bad += reject(validate, a, ((1, 1), (0, 2)))
    bad += reject(integer_form, ((1, 1), (2, 4)))
    bad += reject(reduce_basis, ((4, 6), (6, 9)))
    print("[TEST] complete ellipsoid comparisons", checks, "points before shears", total,
          "intervals", 15*4*12, "rejected", bad)


def parity_checks(deep):
    n, z = tune(10**35, 3)
    checks = count = 0
    for lift, ph in branches(n, pi(z)):
        w, b = base(n, lift)
        for j in ((-32, -5, -1, 0, 1, 2, 6, 16, 31, 48) if deep else (-3, 0, 6)):
            pair = w+j, b
            seed = value(*evaluate(pair, ph, shift3(ph)))
            # Brute force using only the half-price bound.
            bound = 10*(sum(pair)-2*seed)
            width = 1+isqrt((2*bound)//1)
            choices = [tuple(v+2*t for t in range(-width, width+1) if abs(v+2*t) <= width)
                       for v in shift3(ph)]
            best = seed
            for y in product(*choices):
                a, r, k = y
                if HALF*a*a+r*r+k*k <= bound:
                    best = max(best, value(*evaluate(pair, ph, y)))
                    count += 1
            stats = Counter()
            require(search(pair, ph, seed-1000, stats)[0] == best)
            require(search(pair, ph, best, stats)[0] == best)
            require(search(pair, ph, best+1, stats) is None)
            checks += 1
    print("[TEST] parity maxima", checks, "direct triples", count, "thresholds", 3*checks)


def centre_check(n, loss):
    t, x0, p = start(n)
    low, high = target(n)
    require(t <= low and high <= t+2)
    d, h, squares = coeff = data(n, x0, p)
    goal = t-loss
    body = cover(n, p, coeff, goal)
    require(body is not None)
    gram, u, rad = body
    # Verify the exact score identity on a determining set for quadratics.
    for j, k in product([(0,)*6, *identity(6)], repeat=2):
        w = move(j, 1, k)
        test = real_counts(n, move(x0, 1, w))
        s = d+sum(a*b for a, b in zip(h, w, strict=True))
        for price, (q, c, height) in zip((LEFT, HALF, p), squares, strict=True):
            value1 = height+(price-p)*s+F(s*s, n)-norm2(q, move(w, -1, c))
            require(mix(test, price) == value1)
    for _, x in projections(n, x0, p, coeff, goal, loss+200002, Counter()):
        require(norm2(gram, move(move(x, -1, x0), -1, u)) <= rad)


def literal_checks():
    n = 41
    cuts = (22, 9, 14, 28, 43, -15, -8, 0, 6, 13)
    eta = phase(cuts)
    flips = (1, 4)
    for white in (True, False):
        for width, height in product((0, 21, n), (0, 16, n)):
            count = sum(line_colours(y, x, cuts, eta, flips) == (int(white),)*4
                        for x in range(width) for y in range(height))
            require(count == rectangle(width, height, cuts, eta, flips, white))
    print("[TEST] literal line-colour rectangles", 18)


def check(n, stats):
    a, cuts, eta, flips = result = optimum(n, stats)
    w, b = verify(n, result)
    uw, ub = sorted_counts(n, cuts, eta)
    dw, db, tags = exchange(uw, ub, cuts, eta)
    require((w, b) == (uw+dw, ub+db) and tags == flips and max(w, b)-a <= 2)
    return result


def progression_checks():
    # Regression cases on six progressions. Each value is searched afresh.
    records = ((1, 1, 2), (3, 0, 0), (5, 1, 1), (7, 0, 1), (9, 0, 0), (11, 0, 0))
    total = 0
    stats = Counter()
    for r, gain, sigma in records:
        n, z = tune(SEED, r)
        _, w, b = actual(n, z)
        size = min(w, b)+gain
        for j in (0, 1, 123456, 10**11):
            m = n-12*j
            twice = F(7*(m*m-n*n), 24)
            expected = size+((twice+sigma)//2 if j else 0)
            require(check(m, stats)[0] == expected)
            total += 1
    print("[TEST] progression samples matched", total, "quadrant recounts", total)


def samples(deep):
    stats = Counter()
    n, _ = tune(SEED, 1)
    cases = [10**30+1, 10**168+1, 10**210+1, n+2]
    if deep:
        cases += [n+i for i in range(4, 11, 2)]
        cases += [10**840+1]
    for m in cases:
        a, cuts, eta, flips = result = check(m, stats)
        t, _, _ = start(m)
        if m == 10**30+1:
            for colour in (True, False):
                for j in (0, a//2, a-1):
                    queen(m, result, colour, j)
        if n+2 <= m <= n+10:
            require(t-a > 10**28)
    bad = reject(verify, m, (a+1, cuts, eta, flips))
    bad += reject(verify, m, (a, cuts, (eta[0]+1, *eta[1:]), flips))
    bad += reject(optimum, 10**100)
    bad += reject(optimum, 49)
    bad += reject(queen, m, result, True, a)
    print("[TEST] sample searches", len(cases), "through", len(str(m)), "digits, rejected", bad)
