"""A common sublattice and the least rounding loss."""
from itertools import product
from .transverse import F, solve, move, scale, identity, require, reject
from normal import (LINEAR, DIVISORS, add_directions, insert, pi,
                    dot, raw, zero, phase, HALF)
from formula import parity_costs

FREE = (1, 3, 4, 5, 6, 7)
INITIAL = 3, 1, 1, -7
DEN = 10**8
ENDPOINTS = 42522410, 42522411
GAP = F(7, 200)


def triple(z):
    v = tuple(dot(r, z) for r in LINEAR)
    require(all(u%1 == 0 for u in v))
    return tuple(map(int, v))


def split(a, b, c):
    """Effects (2a,b,c) on the three linear numerators."""
    return b-2*a, 0, a, 0, 0, 0, 0, 0, 2*b-8*a-c, 0


def fixed():
    for j in FREE:
        u = identity(10)[j]
        a, b, c = triple(u)
        require(a%2 == 0)
        yield move(u, -1, split(a//2, b, c))


FIXED = tuple(fixed())
BASIS = tuple(scale(1+int(j in (5, 6)), row) for j, row in zip(FREE, FIXED, strict=True))
LATTICE = tuple(pi(row) for row in BASIS)


def bits(cuts):
    return tuple(cuts[i]%2 for i in (4, 5, 9, 8))


def eta_bit(v):
    require(v%2 == 1)
    return ((1-v)//2)%2


def compatible(v, y):
    a, b, c = v
    s, l, r, k = y
    require(a%2 == 1 and (s+l-b)%2 == (r+k-c)%2 == 0)


def leader(n, v, s, r):
    a, b, c = v
    start = (*zero(n), HALF)
    i, j, k = triple(start)
    require((a-i)%2 == 0)
    z = move(start, 1, split((a-i)//2, b-j, c-k))
    p = bits(raw(n, z))
    z = move(move(z, (s-p[0])%2, FIXED[3]), (r-p[2])%2, FIXED[4])
    require(triple(z) == v)
    require(bits(raw(n, z)) == (s, (b-s)%2, r, (c-r)%2))
    return z


def labels():
    for a, b, c, s, r in product(range(-7, 10, 2), range(-3, 4),
                                  range(-3, 5), range(2), range(2)):
        yield (a, b, c), s, r


def winner(a, b, sign):
    require(abs(a) == abs(b) == abs(sign) == 1)
    return (a, b, 0), scale(F(sign, 2), INITIAL)


def integer_costs(z):
    """White and black parity costs times 16 for eta = z/2."""
    s, l, r, k = z
    return ((s-l)**2+2*r*r+2*k*k,
            (s-r)**2+2*l*l-2*k*k+(s+k)**2)


def polar_check():
    for a, b in product(identity(4), repeat=2):
        y = move(a, 1, b)
        w, z = parity_costs(scale(HALF, y))
        require(integer_costs(y) == (12-16*w, 10-16*z))
    require(integer_costs(INITIAL) == (104, -76))


def enumerate_costs():
    # 16, 28, 32, 72 divide 2016.
    cap = 2016*DEN
    levels = (cap//72+72*p+504*(45*p-19*DEN) for p in ENDPOINTS)
    low = tuple(levels)
    second = [cap]*2
    count = 0
    require(max(low)+GAP*cap < F(cap, 10))
    # Larger half-integers already cost 1/10 by the parity minor bound.
    for y in product(range(-19, 20, 2), repeat=4):
        count += 1
        w, z = integer_costs(y)
        s, l, r, k = map(eta_bit, y)
        b, c = (s+l)%2, (r+k)%2
        optimal = y == INITIAL or y == scale(-1, INITIAL)
        for i, p in enumerate(ENDPOINTS):
            v = cap//72+72*p*b+63*(DEN-p)*c+126*(p*w+(DEN-p)*z)
            if optimal:
                require((b, c) == (1, 0) and v == low[i])
                # The least nonzero increases of a^2,b^2,c^2 are 8,8,4.
                v += min(8*(cap//72), 576*p, 252*(DEN-p))
            if v < second[i]:
                second[i] = v
    require(count == 20**4)
    gap = min(F(a-b, cap) for a, b in zip(second, low, strict=True))
    require(gap > GAP)
    print("[CERTIFIED] offsets", count, "two endpoint tests each, discrete gap at least", gap)


def check_basis(basis):
    for i in range(3):
        a = identity(3)[i]
        require(triple(split(*a)) == (2*a[0], *a[1:]))
    require(all(triple(x) == (0, 0, 0) for x in FIXED))
    for j, x in zip(FREE, FIXED, strict=True):
        require(tuple(x[k] for k in FREE) == tuple(int(j == k) for k in FREE))
    require(abs(solve(basis, (0,)*6)[0]) == 2016)
    require(basis == tuple(pi(r) for r in BASIS))
    for n in (1, 3):
        z = (*zero(n), HALF)
        require(triple(z) == (7*n+6, (7*n+1)//2, -3*n-1))
        u = raw(n, z)
        require(u == (0, 0, 0, 0, (7*n+1)//2, 0, 0, 0, 0, 0))
        require(move(raw(n+12, z), -1, u) == (6, 3, 6, 9, 12, -4, 0, 0, 0, 4))
        for row in ((0,)*10, *identity(10)[:9]):
            x = move(z, 1, row)
            compatible(triple(x), bits(raw(n, x)))
        for j, row in zip(FREE, FIXED, strict=True):
            p = bits(move(raw(n, move(z, 1, row)), -1, u))
            require(p == (int(j == 5),)*2+(int(j == 6),)*2)


def label(leader_z, n):
    # Reduce arbitrary triples to the representatives in labels().
    left = -7, -3, -3
    shifts = tuple((a-i)//d for i, a, d in zip(left, triple(leader_z), DIVISORS, strict=True))
    z = add_directions(leader_z, shifts)
    s, l, r, k = bits(raw(n, z))
    v = triple(z)
    compatible(v, (s, l, r, k))
    return v, s, r


def tests(full):
    polar_check()
    check_basis(LATTICE)
    bad = reject(check_basis, (scale(2, LATTICE[0]), *LATTICE[1:]))
    bad += reject(compatible, (1, 0, 0), tuple(map(eta_bit, INITIAL)))
    require(len(set(labels())) == 2016)
    for n in range(1, 12, 2):
        seen = set()
        for a, b, sign in product((-1, 1), repeat=3):
            v, y = winner(a, b, sign)
            s, l, r, k = map(eta_bit, scale(2, y))
            z = leader(n, v, s, r)
            require(all((x-t)%2 == 0 for x, t in zip(y, phase(raw(n, z)), strict=True)))
            seen.add(label(z, n))
        require(len(seen) == 8)
    print("[CERTIFIED] index 2016, eight minimal classes in each odd residue, rejected", bad)
    if full:
        for n in (1, 11):
            for w in labels():
                z = leader(n, *w)
                # Same projection through the section at the next size.
                offset = (*zero(n+12), HALF)
                y = move(offset, 1, insert(move(pi(z), -1, pi(offset)), 0))
                require(pi(z) == pi(y) and label(y, n+12) == w)
        print("[CERTIFIED] independent reconstruction of 4032 labels via the active section")
