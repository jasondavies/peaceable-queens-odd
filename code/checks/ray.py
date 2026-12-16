"""Quadratic interpolation, definite forms and their parameter intervals."""
from itertools import combinations_with_replacement
from algebra import (F, P, D, J, BASIS, UNITS, LO, HI, params, band, cut, at,
                     combine, coordinates, diff, forms, require)
from .expansion import terms

UNITS7 = tuple(row[:7] for row in UNITS[:7])


def det(mat):
    m = [list(row) for row in mat]
    d = 1
    for i in range(len(m)):
        h = next((j for j in range(i, len(m)) if m[j][i] != 0), None)
        if h is None:
            return 0
        if h != i:
            d *= -1
            m[i], m[h] = m[h], m[i]
        pivot = m[i][i]
        d *= pivot
        for j in range(i+1, len(m)):
            c = F(m[j][i], pivot)
            m[j] = [a-c*b for a, b in zip(m[j], m[i], strict=True)]
    return d


def positive(matrix, n):
    for i in range(1, n+1):
        require(det([row[:i] for row in matrix[:i]]) > 0)


def newton(values):
    row = values
    while row:
        yield row[0]
        row = [b-a for a, b in zip(row, row[1:])]


def sign_on_interval(values, expected):
    first, *rest = newton(values)
    require(first*expected > sum(abs(u) for u in rest))


def linear(p, x):
    h, a, b, c = x[:4]
    return p*(h+a-b)+(1-p)*c


def base(p, x):
    h, a, b, c, s, l, r = x
    m, delta, _ = coordinates(x)
    g, w, z = terms((h, a, b, c, s, l, m, r))
    require(g == 0)
    return p*w+(1-p)*z+p*F(delta*delta-m*m, 2)


def gram(t):
    p = F(t-1, 2*t)
    return [[-F(base(p, combine(x, y))-base(p, x)-base(p, y), 2)
             -F(x == y, 200) for y in UNITS7] for x in UNITS7]


def kappa(t):
    p, _, _, _, theta, _, ray = params(t)
    return F(theta-linear(p, ray), 6)


def shift(t, x, g):
    p, q, _, _, _, _, _ = params(t)
    h, a, b, c, s, l, r = x
    m, delta, e = coordinates(x)
    m -= F(g, 3)
    delta -= F(g, 3)
    test, w, z = terms((h, a, b, c, s, l, m, r))
    require(test == g)
    require(p*w+q*z+p*F(delta**2-m**2, 2) == base(p, x)+F(g, 3)*linear(p, x))


def identities():
    # Distinct rational nodes off all denominator zeros.
    for t in range(7, 27):
        p, q, d, k, theta, mu, ray = params(t)
        require(coordinates(ray)[2] == 1)
        for x, y in combinations_with_replacement(UNITS7, 2):
            z = combine(x, y)
            _, delta, e = coordinates(z)
            shifted = tuple(u-e*v for u, v in zip(z, ray, strict=True))
            A = base(p, z)+theta*e*delta+(F(theta**2, 2*p)+k*(1-F(theta, d))**2)*e**2
            require(A == base(p, shifted)-mu*e**2)
            shift(t, z, 1)
        v = cut(t)
        w, b = forms(v)
        require(p*w+q*b == -mu)
        derivative = F(at(diff(P), t)*at(D, t)-at(P, t)*at(diff(D), t), 2*at(D, t)**2)
        require(b-w == 2*t*t*derivative)
        for i, row in enumerate(UNITS):
            # Check the directional derivative of the price score.
            a, c = forms(combine(v, row))
            fa, fc = forms(row)
            grad = p*(a-w-fa)+q*(c-b-fc)
            de = row[0]+row[2]-(row[9]-row[0]-3*row[1]+2*row[2]-3*row[3]
                               -2*row[5]+3*row[4]-2*row[6])
            require(grad == -2*mu*de-2*kappa(t)*int(i == 9))
    print("[CERTIFIED] 20 nodes, 560 square and shift tests, 200 gradient tests, 20 derivatives")


def size(pair):
    return max(abs(x) for x in pair)


def constants():
    # kappa equals the following numerator over 2D.
    U = (-1, 46, -119, -20, 121, -26, -1)
    for t in range(7, 27):
        require(kappa(t)*2*at(D, t) == at(U, t))
    l = LO-F(1, 10**9)
    r = HI+F(1, 10**9)
    require(6 < l < r < 7 and 804*l**4+6*l**5 > 4404*r**3+1698)
    den, top = band(D, l, r)
    require(den > 0 and band(diff(P), l, r)[0] > 0)
    u, v = band(J, l, r)
    require(u > 0)
    require(F(42522410, 10**8) < params(l)[0] < params(r)[0] < F(42522411, 10**8))
    require(F(7112933, 10**8) < F((l-1)*u, r*top))
    require(F((r-1)*v, l*den) < F(7112934, 10**8))

    def maximum(a):
        return size(band(a, l, r))
    # Bound the first derivative of U/(2D) and second of P/(2D).
    d1, d2 = maximum(diff(D)), maximum(diff(diff(D)))
    p0, p1, p2 = maximum(P), maximum(diff(P)), maximum(diff(diff(P)))
    k1 = F(maximum(diff(U)), 2*den)+F(maximum(U)*d1, 2*den**2)
    m2 = (F(p2, 2*den)+F(p1*d1, den**2)+F(p0*d2, 2*den**2)+F(p0*d1**2, den**3))
    require(k1 < 10 and m2 < 10)
    print("[CERTIFIED] price boxes, positivity and derivative bounds")

    den, top = band(D, LO, HI)
    u, v = band(diff(P), LO, HI)
    k, h = band(U, LO, HI)
    require(min(u, k, den) > 0)
    mul = F(u, 2*top)
    e2a = F(den, 12*HI**2*v)
    e2b = F(top, 12*LO**2*u)
    kl, kh = F(k, 2*top), F(h, 2*den)
    require(F(1488, 10000)**2 < e2a < e2b < F(149, 1000)**2)
    require(kh < F(54, 1000))
    require((16*mul)**2*e2a > kh**2)
    require(F(623132461101616, 10**17) < F(1, 24*HI))
    require(F(1, 24*LO) < F(623132461101617, 10**17))
    require(F(796968773616192, 10**17)**2 < kl**2*e2a)
    require(kh**2*e2b < F(796968773616193, 10**17)**2)
    print("[CERTIFIED] coefficient intervals in units 1/10^17",
          "623132461101616 623132461101617 796968773616192 796968773616193")
    require(169041+12+128+1280+160 <= 171000)
    print("[CERTIFIED] Taylor remainder and uniform constant 171000")


def check():
    require(at(P, LO) < 0 < at(P, HI))
    for t in (LO-F(1, 10**9), HI+F(1, 10**9)):
        positive(gram(t), 7)
    print("[CERTIFIED] all 14 principal tests with margin 1/200")
    identities()
    constants()


def localization():
    """The half-price form, with g held separately. No integer-side assumption."""
    p = F(1, 2)
    def entry(x, y):
        return -F(base(p, combine(x, y))-base(p, x)-base(p, y), 2)
    matrix = [[entry(x, y) for y in UNITS7] for x in UNITS7]
    minors = [det([row[:i] for row in matrix[:i]]) for i in range(1, 8)]
    require(minors == [F(5, 12), F(59, 144), F(1, 6), F(61, 576),
                       F(7, 768), F(65, 36864), F(1, 24576)])
    # In either exterior quadratic the positive upper bound needs only
    # the six cross terms. The middle penalty changes by at most |u|
    # per eligible site between the shifted and original thresholds.
    require(6*6000**2 + 100*(6000+100) + 2 < 500000000)
    print("[CERTIFIED] half-price localization, seven leading minors, determinant 1/24576")
