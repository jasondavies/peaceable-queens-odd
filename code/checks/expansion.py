"""Exact switch formula. Positions are indexed by zero-based line labels."""
from fractions import Fraction as F


def require(value):
    if not value:
        raise ValueError("switch expansion")


class Line:
    def __init__(self, start, changes, offset):
        self.start = start
        self.changes = frozenset(changes)
        self.offset = offset
        self.coeffs = {start: 1}
        for k in self.changes:
            direction = 1 if k >= start else -1
            self.coeffs[k] = self.coeffs.get(k, 0)-direction
            self.coeffs[k+1] = self.coeffs.get(k+1, 0)+direction
        self.coeffs = {k: c for k, c in self.coeffs.items() if c}
        self.u = sum(k*c for k, c in self.coeffs.items())
        self.mean = self.u+offset-F(1, 2)
        self.eta = F(sum(c*(1-2*(k%2)) for k, c in self.coeffs.items()), 2)
        self.second = sum(c*(k+offset-F(1, 2))**2 for k, c in self.coeffs.items())

    def __call__(self, i):
        return (i < self.start) != (i in self.changes)

    def moment(self, split):
        # A line's centre is its zero-based index plus offset.
        radius = 2*len(self.changes)+2
        points = self.changes.union(range(self.start-radius, self.start+radius+1))
        result = 0
        for i in points:
            t = self.mean
            if split:
                t += (2*(i%2)-1)*self.eta
            x = i+self.offset
            if self(i) != (x < t):
                result += abs(x-t)
        v = self.mean**2+2*result
        if split:
            v += self.eta**2-F(1, 4)
        require(v == self.second)
        return result

    def tails(self):
        left = right = 0
        lo, hi = min(self.coeffs), max(self.coeffs)
        for i in range(min(lo, 0), max(hi, 0)+1):
            if i < 0 and not self(i):
                left -= i
            if i > 0 and self(i):
                right += i
        return left, right


def references(n):
    return (F(n, 2), F(n, 4), F(n, 2), F(3*n, 4), n, -F(n, 3), F(0), F(n, 3))


def parameters(n, lines):
    data = []
    for t, (line, target) in enumerate(zip(lines, references(n), strict=True)):
        shift = F(1, 2) if t < 4 else int(t == 4)
        require(line.offset == shift)
        for k in line.coeffs:
            require(abs(k+shift-F(1, 2)-target)*(30 if t == 6 else 46) <= n)
        data.append(line.mean-target)
    return tuple(data)


def terms(data):
    h, a, b, c, s, l, m, r = data
    g = h+3*a-2*b+3*c+s+2*l-3*m+2*r
    z = -F(1, 2)*(h*h+a*a+b*b+c*c)-F(1, 4)*s*s
    w = z-l*l*F(1, 4)-r*r*F(1, 2)+h*a+c*s-a*m+h*r-b*l+s*l*F(1, 2)
    t = z-l*l*F(1, 2)-r*r*F(1, 4)+h*c+a*s-c*m+h*l-b*r+s*r*F(1, 2)
    return g, w, t


def external(n, lines):
    g, w, b = terms(parameters(n, lines))
    common = F(7*n*n, 48)+F(1, 2)-sum(row.moment(False) for row in lines[:4])
    S, L, M, R = lines[4:]
    ps, pl, pr = (line.eta**2+2*line.moment(True) for line in (S, L, R))
    left, right = M.tails()
    w += common+n*g*F(1, 12)-(ps+pl+2*pr)*F(1, 4)+S.eta*L.eta*F(1, 2)-left
    b += common-n*g*F(1, 12)-(ps+pr+2*pl)*F(1, 4)+S.eta*R.eta*F(1, 2)-right
    require(w.denominator == b.denominator == 1)
    return int(w), int(b)


def middle(n, lines):
    h, _, b, _, s, _, m, _ = lines
    # Every central agreement lies inside this enlarged box.
    w = z = 0
    window = range(n*2//5, n*3//5+1)
    for x in window:
        for y in window:
            if h(y) == (not b(x)) == s(x+y) == (not m(y-x)):
                if h(y):
                    w += 1
                else:
                    z += 1
    return w, z


def both(n, lines):
    p, q = external(n, lines)
    w, b = middle(n, lines)
    return p+w, q+b
