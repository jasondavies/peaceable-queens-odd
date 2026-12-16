"""Positive rational forms, integer basis reduction and full ellipsoid enumeration."""
from fractions import Fraction as F
from math import lcm, isqrt


def require(test):
    if not test:
        raise ValueError("invalid lattice certificate")


def dot(x, y):
    return sum(u*v for u, v in zip(x, y, strict=True))


def move(x, t, y):
    return tuple(u+t*v for u, v in zip(x, y, strict=True))


def scale(t, x):
    return tuple(t*u for u in x)


def mv(a, x):
    return tuple(dot(r, x) for r in a)


def tr(a):
    return tuple(zip(*a, strict=True))


def norm2(a, x):
    return dot(mv(a, x), x)


def identity(n):
    return tuple(tuple(int(j == i) for j in range(n)) for i in range(n))


def plus(a, t, b):
    return tuple(move(x, t, y) for x, y in zip(a, b, strict=True))


def times(t, a):
    return tuple(scale(t, x) for x in a)


def outer(x, y):
    return tuple(scale(t, y) for t in x)


def integer_form(a):
    require(a and tuple(map(tuple, a)) == tr(a))
    q = lcm(*(x.denominator for r in a for x in r))
    return q, tuple(tuple(int(x*q) for x in r) for r in a)


def exact(a, b):
    c, d = divmod(a, b)
    require(d == 0)
    return c


def solve(a, y):
    """Solve a square nonsingular system. Return determinant as well."""
    n = len(a)
    require(len(y) == n and all(len(r) == n for r in a))
    u = [list(row)+[v] for row, v in zip(a, y, strict=True)]
    det = 1
    for j in range(n):
        i = next((k for k in range(j, n) if u[k][j]), None)
        require(i is not None)
        if i != j:
            u[i], u[j] = u[j], u[i]
            det = -det
        pivot = u[j][j]
        det *= pivot
        for k in range(j+1, n):
            if u[k][j]:
                t = F(u[k][j], pivot)
                for l in range(j+1, n+1):
                    u[k][l] -= t*u[j][l]
    x = [0]*n
    for j in reversed(range(n)):
        x[j] = F(u[j][-1]-dot(u[j][j+1:n], x[j+1:]), u[j][j])
    require(mv(a, x) == tuple(y))
    return det, tuple(x)


def lower(a, basis):
    """Prefix Gram determinants and scaled Gram-Schmidt coefficients."""
    n = len(a)
    rows = [mv(a, row) for row in basis]
    m = [list(mv(basis, u)) for u in rows]
    prefix = [1]
    for j in range(n):
        top = m[j][j]
        require(top > 0)
        for i in range(j+1, n):
            for k in range(j+1, i+1):
                m[i][k] = exact(top*m[i][k]-m[i][j]*m[k][j], prefix[-1])
        prefix.append(top)
    return prefix, m


def lovasz(d, u, k):
    return 4*(d[k-1]*d[k+1]+u[k][k-1]**2) >= 3*d[k]**2


def validate(a, basis):
    n = len(a)
    require(len(basis) == n and all(len(r) == n for r in basis))
    require(all(type(t) is int for r in basis for t in r))
    require(abs(solve(basis, [0]*n)[0]) == 1)
    d, u = lower(a, basis)
    for k in range(1, n):
        require(lovasz(d, u, k))
        require(all(2*abs(u[k][j]) <= d[j+1] for j in range(k)))
    return d, u


def reduce_basis(a, seed=None):
    """LLL with delta 3/4 on an integral Gram matrix, row convention."""
    n = len(a)
    basis = list(identity(n) if seed is None else seed)
    d, u = lower(a, basis)
    k = 1
    while k < n:
        for j in reversed(range(k)):
            r = (2*u[k][j]+d[j+1])//(2*d[j+1])
            if r:
                basis[k] = move(basis[k], -r, basis[j])
                for i in range(j+1):
                    u[k][i] -= r*u[j][i]
        if lovasz(d, u, k):
            k += 1
            continue
        basis[k-1], basis[k] = basis[k], basis[k-1]
        # Only one prefix determinant changes. The two affected columns
        # follow by eliminating the earlier row in the exchanged order.
        t = u[k][k-1]
        den = d[k]
        d[k] = exact(d[k-1]*d[k+1]+t*t, den)
        for j in range(k-1):
            u[k-1][j], u[k][j] = u[k][j], u[k-1][j]
        u[k-1][k-1] = d[k]
        for j in range(k+1, n):
            x, y = u[j][k-1], u[j][k]
            u[j][k-1] = exact(t*x+d[k-1]*y, den)
            u[j][k] = exact(d[k+1]*x-t*y, den)
        k = max(1, k-1)
    d, u = validate(a, basis)
    return tuple(basis), d, u


def square_root(x, denom):
    require(denom >= 1 and x >= 0)
    r = isqrt((x.numerator*denom*denom)//x.denominator)
    return F(r, denom), F(r+1, denom)


def consecutive(v, d, radius2):
    """Integers j with (d*j-v)^2<=radius2, starting nearest."""
    require(radius2 >= 0 and d > 0)
    k = isqrt(radius2)
    lo, hi = -((k-v)//d), (v+k)//d
    r = (2*v+d)//(2*d)
    if lo > hi:
        return
    require(lo <= r <= hi)
    yield r
    for j in range(1, max(r-lo, hi-r)+1):
        if r-j >= lo:
            yield r-j
        if r+j <= hi:
            yield r+j


def precondition(g, q, stride=48):
    """Return a unimodular starting basis. Only the final exact reduction is used."""
    n = len(g)
    basis = identity(n)
    bits = max(abs(x).bit_length() for r in g for x in r)
    limit = 2*bits+100
    for k in range(bits-stride, max(0, q.bit_length()-20)-stride, -stride):
        rows = []
        for i, row in enumerate(basis):
            y = move(mv(g, row), 1 << max(0, k), row)
            rows.append(mv(basis, y))
        shift = max(0, max(abs(x).bit_length() for r in rows for x in r)-120)
        # The diagonal cushion dominates the rounding error in operator norm.
        approx = tuple(tuple((x >> shift)+n*int(i == j) for j, x in enumerate(r))
                       for i, r in enumerate(rows))
        u = reduce_basis(approx)[0]
        basis = tuple(mv(tr(basis), r) for r in u)
        if any(abs(x).bit_length() > limit for r in basis for x in r):
            return identity(n)
    return basis


def points(a, centre, radius2, offset, step=1):
    """All x in offset + step Z^n with (x-centre)^T a (x-centre)<=radius2."""
    n = len(a)
    require(step > 0 and radius2 >= 0)
    q, g = integer_form(a)
    basis, d, u = reduce_basis(g, precondition(g, q))
    zero = tuple(F(t-s, step) for s, t in zip(offset, centre, strict=True))
    det, origin = solve(tr(basis), zero)
    require(abs(det) == 1)
    limit = F(q*radius2, step**2)
    den = lcm(limit.denominator, *(v.denominator for v in origin))
    wanted = tuple(int(v*den) for v in origin)
    budget = int(limit*den**2)
    coords, delta = [0]*n, [0]*n
    bt = tr(basis)

    def visit(i, left):
        if i < 0:
            require(left+norm2(g, mv(bt, delta)) == budget)
            yield move(offset, step, mv(bt, coords))
            return
        target = wanted[i]*d[i+1]-sum(u[j][i]*delta[j] for j in range(i+1, n))
        div = den*d[i+1]
        for t in consecutive(target, div, d[i]*left):
            coords[i] = t
            delta[i] = den*t-wanted[i]
            rest = exact(d[i]*left-(div*t-target)**2, d[i+1])
            require(rest >= 0)
            yield from visit(i-1, rest)

    yield from visit(n-1, budget*d[n])
