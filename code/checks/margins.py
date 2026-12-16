"""Margins on all four families, finite windows and polynomial checks."""
from .expansion import F, require, references, terms, Line
from itertools import product


def cell(j, x, y):
    h = 2*y < 1
    c = 4*x < 1 or 2 <= 4*x < 3
    s = x+y < 1
    d = 3*(y-x)
    w = d < -1 or 0 < d < 1
    tests = [h, c, s, w]
    old = tests.pop(j)
    if j in (0, 1) and 4*abs(y-x) >= 3:
        tests[-1] = not old
    if all(tests) or not any(tests):
        return 1 if old == tests[0] else -1
    return 0


def section(j, t):
    n = 192
    total = 0
    for i in range(n):
        u = F(2*i+1, 2*n)
        x, y = ((u, t), (t, u), (u, t-u), (u, t+u))[j]
        if 0 <= x <= 1 and 0 <= y <= 1:
            total += cell(j, x, y)
    return total


def allowed(k, i):
    if k == 0:
        return 0 <= i <= 96 and abs(i-48) >= 2
    if k == 1:
        return 0 <= i <= 96 and min(abs(i-j) for j in (24, 48, 72)) >= 2
    if k == 2:
        return 64 <= i <= 128 and abs(i-96) >= 2
    return abs(i) <= 60 and abs(abs(i)-32) >= 2 and abs(i) >= 3


def margins():
    tests = 0
    loss = []
    for j in range(4):
        values = [section(j, F(i, 96)) for i in range(-96, 193) if allowed(j, i)]
        tests += len(values)
        loss.append(min(values))
    require(loss == [8, 4, 4, 3])
    print("[CERTIFIED] endpoint tests", tests, "minimum margins in 192nds", *loss)


def guards(t):
    H, A, B, C, S, L, M, R = t
    require(0 < A < B < C < 1 and 0 < H < 1 and 0 < S < 2 and -1 < L < M < R < 1)
    # Left rectangle, including the corner at the origin.
    require(H+A < S and L < -A and 0 < A+M < H and 0 < H-R < A)
    # Middle difference and right outer piece.
    require(H-B < R and 0 < B+M and H-M < C)
    require(0 < B+L and C+L < H and 0 < S-C)
    require(2*B < S-L < 2*C)
    # The central component lies within the sampled central box.
    require(5*B > 2 and 5*(B+M) > 2 and 5*H < 3 and 5*(H-M) < 3)
    # Pure tails after axis localization.
    require(3*(H+A) > 2 and 3*(H+C) < 4 and 8*H < 5 and 8*(1-H) < 5)


def shifts():
    for flags in product((-1, 1), repeat=8):
        t = [x+F(j, 30 if i == 6 else 46)
             for i, (x, j) in enumerate(zip(references(1), flags, strict=True))]
        guards(t)
    require(F(1, 48)+F(1, 10**13) < F(1, 46))
    require(F(1, 32)+F(1, 10**13) < F(1, 30))
    try:
        guards([F(1, 2), F(1, 4), F(1, 2), F(3, 4), 1, -F(1, 4), 0, F(1, 3)])
    except ValueError:
        print("[CERTIFIED] 256 window vertices, rejected overlapping cuts")
        return
    raise AssertionError("bad window")


def polynomial(v):
    n, *x = v
    h, a, b, c, s, l, m, r = x
    g, w, z = terms(x)
    for sign, displacements, value in (
            (1, x, w), (-1, (-h, -c, -b, -a, -s, -r, -m, -l), z)):
        H, A, B, C, S, L, M, R = [y+d for y, d in zip(references(n), displacements, strict=True)]
        raw = (H*A-A*A*F(1, 2)-A*M-(H-R)**2*F(1, 2)
               +(C**2-B**2)*F(1, 2)+(C-B)*L-(2*C+L-S)**2*F(1, 4))
        require(raw == F(7*n*n, 48)+sign*n*g*F(1, 12)+value)


def algebra():
    for i in range(9):
        for j in range(i, 9):
            polynomial([F(int(k == i)+int(k == j)) for k in range(9)])
    print("[CERTIFIED] homogeneous identities in both orientations at 45 vectors")
    tests = 0
    for origin in (F(1, 2), 0, 1):
        for bits in range(1 << 9):
            flips = [i for i in range(-4, 5) if bits >> (i+4) & 1]
            line = Line(0, flips, origin)
            require(sum(line.coeffs.values()) == 1)
            for j in range(-6, 7):
                require(line(j) == sum(c for k, c in line.coeffs.items() if j < k))
            line.moment(False)
            line.moment(True)
            if origin == 0:
                x, y = line.tails()
                require(x+y == sum(k*(k-1)*c for k, c in line.coeffs.items())//2)
            tests += 1
    print("[CERTIFIED] moment, representation and parity tests", tests)
