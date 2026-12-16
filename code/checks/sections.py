"""Literal tests for the two section sums and the three middle switches."""
from itertools import combinations, product
from random import Random
from .projection import F, reject, require


AXIS = (-5, -3, -1, 1, 3, 5)
DIAGONAL = (-3, -1, 1, 3)


def choices(domain, increasing):
    for subset in combinations(domain, len(domain)//2):
        mask = dict.fromkeys(domain, False)
        mask.update(dict.fromkeys(subset, True))
        moment = sum(abs(x) for x in mask if mask[x] != ((x > 0) == increasing))
        yield mask, moment


def sections():
    # Axis positions are doubled so all indices in the loops are integers.
    rows, sums = 0, 0
    for col, mc in choices(AXIS, True):
        xs = [x for x in range(-63, 64, 2) if col.get(x, x > 0)]
        for row, mr in choices(AXIS, False):
            excess = 0
            for v in range(-18, 19):
                w = sum(row.get(x+2*v, x+2*v < 0) for x in xs)
                u = w-max(-v, 0)
                require(u >= 0)
                excess += u
            require(2*excess == mr+mc)
            rows += 1
        for e, f in product(range(-6, 7, 2), range(-5, 6, 2)):
            for (a, ma), (b, mb) in product(choices(DIAGONAL, False), repeat=2):
                excess = 0
                for v in range(-18, 19):
                    word, shift = (b, f) if v % 2 else (a, e)
                    w = sum(word.get(x+v+shift, x+v+shift < 0) for x in xs)
                    u = w-max(-(v+shift)//2, 0)
                    require(u >= 0)
                    excess += u
                require(2*excess == ma+mb+2*mc)
                sums += 1
    print("[TEST] literal row and sum excess identities", rows, sums)


def marginal(v, f, p, theta, e):
    r, s = max(-v, 0), max(-F(v+f, 2), 0)
    a, b = max(v, 0), max(F(v+f, 2), 0)
    return p*(min(r, s)+v)+theta*e-(1-p)*min(a, b)


def crossings():
    count = 0
    for price, rate in product((42522410, 42522411), (7112933, 7112934)):
        p, theta = F(price, 10**8), F(rate, 10**8)
        q = 1-p
        for e in (10, 30, 80):
            for f in range(e-3, e+4):
                i = F(theta*e, p)
                j = F(theta*e, q-p)
                k = F(q*f-2*theta*e, 2*p-q)
                require(0 < i < j < f < k)
                for v in (*range(-3*e, 3*e), -i, j, k):
                    a = marginal(v, f, p, theta, e)
                    require(8*abs(a) >= min(abs(v+i), abs(v-j), abs(v-k)))
                    require((a >= 0) == (-i <= v <= j or k <= v))
                    count += 1
    print("[TEST] signed marginal and distance tests", count)


def cuts_check(cuts, changes):
    i, j, k, u = cuts
    # All three components are far apart. Cuts are at half-integers.
    locations = (-i, j, k)
    require(-i < j < k < u)
    expected = F((u+i)**2-(u-j)**2+(u-k)**2, 2)-F(1, 8)
    true_value = 0
    wrong = 0
    for v in range(-150, u):
        on = -i < v < j or v > k
        true_value += (u-v)*(on != (v in changes))
        if v in changes:
            wrong += min(abs(v-x) for x in locations)
    require(abs(true_value-expected) <= wrong)


def shifts():
    rng = Random(748)
    for _ in range(500):
        low, mid, high = (rng.randrange(x, x+6) for x in (-62, 17, 88))
        cuts = (F(1, 2)-low, mid-F(1, 2), high-F(1, 2), 172)
        changes = set()
        for v in (low, mid, high):
            k = rng.randrange(15)
            changes.update(rng.sample(range(v-14, v), k))
            changes.update(rng.sample(range(v, v+14), k))
        cuts_check(cuts, changes)
    bad = reject(cuts_check, cuts, {-120})
    print("[TEST] absolute moment tests 500, rejected", bad, "unpaired changes")
