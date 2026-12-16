"""Ten thresholds, parity offsets, exact counts and an optional exchange."""
from fractions import Fraction as F
from ellipsoid import require
from algebra import forms

HALF = F(1, 2)


def zero(n):
    return (-F(n, 2), -F(n, 4), -F(n, 2), -F(3*n, 4),
            -F(1, 2), F(n, 3)-F(1, 2), -F(n, 3)-F(1, 2), F(1, 2), -F(1, 2))


def raw(n, z):
    """Ten displacements (h,a,b,c,m,l,r,i,j,g) to integer line thresholds."""
    require(n%2 == 1 and z[-1] == HALF and len(z) == 10)
    base = tuple(x-y for x, y in zip(z[:9], zero(n), strict=True))
    require(all(x == int(x) for x in base))
    h, a, b, c, m, l, r, i, j = map(int, base)
    s = (7*n+1)//2-h-3*a+2*b-3*c-2*l+3*m-2*r
    return h, a, b, c, s, l, h-b-i, h-b+j, m+i+j, r


def vector(n, cuts):
    h, a, b, c, s, l, i, j, k, r = cuts
    require(n > 0 and all(type(t) is int for t in cuts))
    m = i-j+k
    g = h+3*a-2*b+3*c+s+2*l-3*m+2*r-F(7*n, 2)
    data = h, a, b, c, m, l, r, h-b-i, j-h+b
    return tuple(x+y for x, y in zip(data, zero(n), strict=True))+(g,)


def geometry(n, cuts):
    h, a, b, c, s, l, i, j, k, r = cuts
    z = vector(n, cuts)
    e = h+b-s-HALF
    u = b-h
    v = k-HALF+u
    require(0 < h < n and 0 < a < b < c < n and 0 < s < 2*n)
    require(-n < l < i < j < k < r < n)
    require(100 <= e and 100*max(map(abs, (*z[:7], e, u, s+HALF-n))) <= n)
    require(250*e <= 100*u <= 260*e)
    require(16*e <= 100*z[7] <= 18*e)
    require(46*e <= 100*z[8] <= 49*e)
    require(155*e <= 100*v <= 159*e)
    return e


def phase(cuts):
    """Parity coordinates are ordered S,L,R,K, using raw line labels."""
    return tuple(HALF-cuts[i]%2 for i in (4, 5, 9, 8))


def parity_costs(eta):
    s, l, r, k = map(F, eta)
    return (F(3, 4)-(s-l)**2*F(1, 4)-r*r*HALF-k*k*HALF,
            F(5, 8)-(s-r)**2*F(1, 4)-l*l*HALF+k*k*HALF-(k+s)**2*F(1, 4))


def sorted_counts(n, cuts, eta):
    require(all((v-a)%2 == 0 for v, a in zip(eta, phase(cuts), strict=True)))
    z = vector(n, cuts)
    main = F(7*n*n, 48)
    w, b = forms(z)
    pw, pb = parity_costs(eta)
    a = main+F(n*z[-1], 12)+w+pw
    c = main-F(n*z[-1], 12)+b+pb
    require(a.denominator == c.denominator == 1)
    return int(a), int(c)


def unsorted(n, cuts, eta, moments):
    """Moments in order H,A,B,C,S,L,I,J,K,R. S,L,K,R are split by parity."""
    require(all(type(x) is int and x >= 0 for x in moments))
    h, a, b, c, s, l, i, j, k, r = moments
    require(all(x%2 == 0 for x in (s, l, r, k)))
    w, z = sorted_counts(n, cuts, eta)
    return (w-h-a-b-c-s//2-l//2-r-i+j-k,
            z-3*h-a-b-c-s-l-r//2-j+k//2)


def value(w, b):
    return min((w+b)//2, (w+2*b)//3)


def exchange(w, b, cuts, eta):
    """Return a signed count change and the two raw difference labels to invert."""
    if w <= b:
        d = (b-w)//2
        start = cuts[7]-1
        return d, -d, (() if not d else (start, start+d))
    d = (w-b)//3
    # On even raw indices the first white line is one above the parity threshold.
    start = cuts[8]-HALF-eta[3]+1
    require(start%2 == 0)
    return -2*d, d, (() if not d else (int(start), int(start)-2*d))


def candidate(n, z, eta):
    cuts = raw(n, z)
    e = geometry(n, cuts)
    require(100*max(map(abs, eta)) <= e)
    w, b = sorted_counts(n, cuts, eta)
    require(20*abs(w-b) <= e)
    x, y, flips = exchange(w, b, cuts, eta)
    score = value(w, b)
    require(score == min(w+x, b+y))
    return score, cuts, flips


def bit(t, position, eta=None):
    if eta is None:
        return int(position < t)
    boundary = t-HALF+(2*(position%2)-1)*eta
    return int(position < boundary)


def line_colours(row, column, cuts, eta, flips=()):
    """The four colours at a cell. Zero-based indices and white equal to one."""
    h, a, b, c, s, l, i, j, k, r = cuts
    x, y = column, row
    total, diff = x+y, y-x
    axis = bit(a, x)-bit(b, x)+bit(c, x)
    diag = (bit(l, diff, eta[1])-bit(i, diff)+bit(j, diff)
            -bit(k, diff, eta[3])+bit(r, diff, eta[2]))
    return bit(h, y), axis, bit(s, total, eta[0]), diag ^ (diff in flips)
