"""A sextic field basis, its integral projection and uniform spacing."""
from algebra import (F, D, P, at, band, cut, diff, HI, LO, UNITS, combine as add,
                     forms, interpolate, pi, ACTIVE, KERNEL, require)
from .ray import det
from formula import zero


def reject(f, *args):
    try:
        f(*args)
    except ValueError:
        return 1
    raise AssertionError("accepted corruption")


def gradient(t, i):
    def difference(v):
        w, b = forms(v)
        return w-b
    x = cut(t)
    return at(D, t)*(difference(add(x, UNITS[i]))-difference(x)-difference(UNITS[i]))


# Rows on the power basis in increasing degree.
MULTIPLY = (
    (-15, 26, 54, -6, -64, 6),
    (28, -59, -114, 14, 140, -6),
    (10, -34, -57, 6, 72, 2),
    (39, -66, -139, 21, 172, -18),
    (-9, 8, 23, -6, -29, 10),
    (7, -20, -35, 2, 42, 5),
)
VOL = 55830044015198208
BOUNDS = (2*10**15, 10**6, 1, 5000, 80000)
BOXES = ((-142, -141), (-2, -1), (-1, 0), (0, 1), (2, 3), (LO, HI))


def numerator(i):
    poly = interpolate([gradient(t, i) for t in range(7, 14)])
    for t in range(14, 21):
        require(at(reversed(poly), t) == gradient(t, i))
    k = poly.pop()
    return tuple(x-k*y for x, y in zip(poly, reversed(P[1:]), strict=True))


def multiply(row):
    last = row[-1]
    return tuple(x-last*y for x, y in zip((0, *row[:-1]), reversed(P[1:]), strict=True))


def combine(coords, basis):
    return tuple(sum(a*b for a, b in zip(coords, col, strict=True))
                 for col in zip(*basis, strict=True))


def validate(rows, matrix):
    b = [rows[i] for i in ACTIVE]
    require(det(b) == -VOL)
    for row, expected in zip(b, matrix, strict=True):
        require(multiply(row) == combine(expected, b))
    for i in range(9):
        require(rows[i] == combine(pi(UNITS[i]), b))
    require(rows[9] == tuple(F(-x-y, 6) for x, y in zip(b[0], b[2], strict=True)))
    for v in KERNEL:
        require(pi(v) == (0,)*6)
    require(abs(det([*KERNEL, *(UNITS[i][:9] for i in ACTIVE)])) == 1)


def refine(a, b, width):
    fa = at(P, a)
    require(a < b and fa*at(P, b) < 0 and width > 0)
    while b-a > width:
        c = F(a+b, 2)
        if at(P, c)*fa < 0:
            b = c
        else:
            a = c
    return a, b


def horner(poly, a, b):
    lo = hi = 0
    for c in poly:
        corners = (a*lo, a*hi, b*lo, b*hi)
        lo, hi = min(corners)+c, max(corners)+c
    return lo, hi


def embeddings(rows, ceilings):
    require(len(BOXES) == 6 and all(b <= c for (_, b), (c, _) in zip(BOXES, BOXES[1:])))
    total = 1
    rounded = []
    for (l, r), bound in zip(BOXES[:-1], ceilings, strict=True):
        a, b = refine(l, r, F(1, 10**16))
        cap = sum(max(map(abs, horner(reversed(row), a, b))) for row in rows[:9])
        require(cap < bound)
        rounded.append(-((-cap)//1))
        total *= bound
    require(at(P, LO) < 0 < at(P, HI))
    lo, hi = band(D, LO, HI)
    require(0 < lo < hi < 3*10**6)
    require(total*3*10**6 < VOL*10**20)
    require(12**6 < 10**7)
    return rounded


def main():
    rows = [numerator(i) for i in range(10)]
    validate(rows, MULTIPLY)
    print("[CERTIFIED] projected determinant", -VOL, "kernel rank 3, invariant under t")
    print("[CERTIFIED] conjugate sums rounded up", *embeddings(rows, BOUNDS))
    print("[CERTIFIED] spacing in units of inverse fifth power, integral 1/10^20, twelfths 1/10^27")
    for n in range(1, 25, 2):
        require(all((12*x).denominator == 1 for x in zero(n)))
        require(pi(zero(n))[0] == F(-13*n-6, 12))
        require(all((x-y).denominator == 1 for x, y in zip(zero(n), zero(n+12), strict=True)))
    require(len({pi(zero(n))[0] % 1 for n in range(1, 12, 2)}) == 6)
    print("[CERTIFIED] all six odd cosets pairwise disjoint in the first projection")
    bad = 0
    for k in range(10):
        damaged = list(rows)
        damaged[k] = tuple(x+(i == k%6) for i, x in enumerate(rows[k]))
        bad += reject(validate, damaged, MULTIPLY)
    for k in range(6):
        damaged = list(MULTIPLY)
        damaged[k] = MULTIPLY[(k+1)%6]
        bad += reject(validate, rows, damaged)
    bad += reject(embeddings, rows, (10**15, *BOUNDS[1:]))
    print("[CERTIFIED] rejected", bad, "projection, multiplication and enclosure changes")
