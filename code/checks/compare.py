"""Compare the reduced calculation to the original ten-cut program."""
from itertools import product
from random import Random
from normal import (F, pi, raw, require, branches, add_directions, lift,
                    vector, sorted_counts, maximum, subtract,
                    offsets, shift3, base, evaluate)
from .projection import reject
from .examples import tune


def check():
    rng = Random(748)
    cases = ties = strict = bad = 0
    for r in range(1, 12, 2):
        n, start = tune(10**45, r)
        for it in range(8):
            v = tuple(q+rng.randint(-10, 10) for q in start[:9])+(F(1, 2),)
            x = pi(v)
            lifts = tuple(branches(n, x))
            for z, ph in lifts:
                require(pi(z) == x and vector(n, raw(n, z)) == z)
                require(maximum(subtract(z, lift(x))) <= 4)
                y = tuple(q+2*rng.randint(-10, 10) for q in shift3(ph))
                off = offsets(ph, y)
                w, b = evaluate(base(n, z), ph, y)
                require((w, b) == sorted_counts(n, raw(n, z), off))
                for d, a, c in product(range(-2, 3), (-2, 0, 2), (-2, 0, 2)):
                    old = add_directions(z, (d, a, c))
                    hm = 1 if d%2 == 0 else -1
                    t = rng.randint(-1, 1)*2
                    before = (hm*(off[0]+t), hm*(off[1]+t), hm*off[2], hm*off[3])
                    p, q = sorted_counts(n, raw(n, old), before)
                    require(w >= p and b >= q)
                    ties += w == p and b == q
                    strict += min(w, b) > min(p, q)
                    cases += 1
                bad += reject(offsets, ph, (y[0]+1, *y[1:]))
    print("[TEST] original comparisons", cases, "ties", ties, "strict improvements", strict,
          "rejected", bad)
