"""Compare the identity with legal agreement counts on literal boards."""
from random import Random
from .expansion import F, Line, require, references, both, parameters, terms


def values(line, n, first=0):
    return [line(i) for i in range(first, first+n)]


def direct(n, lines):
    data = [values(a, n) for a in lines[:4]]
    h, a, b, c = data
    s = values(lines[4], 2*n)
    l, m, r = (values(t, 2*n, -n) for t in lines[5:])
    column = [a[x] or (not b[x] and c[x]) for x in range(n)]
    diff = [l[i] or (not m[i] and r[i]) for i in range(2*n)]
    w = z = 0
    for y, white in enumerate(h):
        for x in range(n):
            if white == column[x] == s[x+y] == diff[n+y-x]:
                if white:
                    w += 1
                else:
                    z += 1
    return w, z


def sample(n, rng, choice):
    for j, x in enumerate(references(n)):
        shift = F(1, 2) if j < 4 else int(j == 4)
        d = 30 if j == 6 else 46
        valid = [i for i in range(x//1-n//d-3, x//1+n//d+4)
                 if d*abs(i+shift-F(1, 2)-x) <= n]
        l, r = valid[0], valid[-1]
        if choice < 2:
            yield Line(r if choice else l, (), shift)
        elif choice in (2, 3):
            yield Line(l, [i for i in range(l, r) if i%2 == choice-2], shift)
        else:
            yield Line(rng.choice(valid), [i for i in range(l, r) if rng.randrange(2)], shift)


def main():
    rng = Random(7048)
    count = area = changes = zeros = 0
    for n in (*range(96, 144), *range(480, 504), 1023, 1024):
        for k in range(6):
            lines = tuple(sample(n, rng, k))
            g, _, _ = terms(parameters(n, lines))
            require((2*g-n)%2 == 0)
            zeros += int(g == 0)
            require(both(n, lines) == direct(n, lines))
            changes += sum(len(x.changes) for x in lines)
            area += n*n
            count += 1
    print("[TEST] boards", count, "cells", area, "line toggles", changes, "zero imbalances", zeros)
    lines = list(sample(193, rng, 5))
    bad = 0
    for j, line in enumerate(lines):
        broken = lines.copy()
        broken[j] = Line(line.start+60, line.changes, line.offset)
        try:
            parameters(193, broken)
        except ValueError:
            bad += 1
    require(bad == 8)
    print("[TEST] rejected", bad, "wrongly placed words")
