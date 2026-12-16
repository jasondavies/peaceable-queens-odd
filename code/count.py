"""Independent quadrant sums, and access to cells of trimmed armies."""
from itertools import product
from ellipsoid import F, require
from normal import phase
from formula import line_colours


def quadrant(s, d):
    if d >= 0:
        u = max(0, s+1)
        return u*(u+1)//2 - max(0, s-d+1)**2//4
    return max(0, s+d+2)**2//4


def threshold(cut, residue, shift=None):
    if shift is None:
        return (cut-residue+1)//2
    v = cut-F(1, 2)-(1-2*(residue%2))*shift
    require(v%1 == 0)
    return (int(v)-residue+1)//2


def intervals(size, events, white):
    require(0 <= size)
    start = 0
    state = True
    for t in (*events, size):
        stop = max(0, min(size, t))
        require(stop >= start)
        if state == white and stop > start:
            yield start, stop
        start = stop
        state = not state


def local_words(cuts, eta, flips, i, j):
    h, a, b, c, s, l, u, v, k, r = cuts
    t = threshold(s, i+j, eta[0])
    diff = j-i
    events = [threshold(l, diff, eta[1]), threshold(u, diff), threshold(v, diff),
              threshold(k, diff, eta[3]), threshold(r, diff, eta[2])]
    require(events == sorted(events) and len(set(events)) == 5)
    switches = set(events)
    for x in flips:
        if (x-diff)%2 == 0:
            at = (x-diff)//2
            switches ^= {at, at+1}
    cols = tuple(threshold(x, i) for x in (a, b, c))
    return cols, (threshold(h, j),), t, sorted(switches)


def in_box(x0, x1, y0, y1, s, d):
    """Count points of the half-open rectangle with x+y<s, y-x<d."""
    return (quadrant(s-1-x0-y0, d-1+x0-y0)-quadrant(s-1-x1-y0, d-1+x1-y0)
            -quadrant(s-1-x0-y1, d-1+x0-y1)+quadrant(s-1-x1-y1, d-1+x1-y1))


def rectangle(width, height, cuts, eta, flips, white):
    """Count all four-line agreements in [0,width) by [0,height)."""
    total = 0
    for i, j in product(range(2), repeat=2):
        cols, rows, s, diffs = local_words(cuts, eta, flips, i, j)
        w, h = threshold(width, i), threshold(height, j)
        for x0, x1 in intervals(w, cols, white):
            for y0, y1 in intervals(h, rows, white):
                def count(limit):
                    return sum((-1)**k*in_box(x0, x1, y0, y1, limit, d)
                               for k, d in enumerate(diffs))
                if white:
                    total += count(s)
                else:
                    total += ((x1-x0)*(y1-y0)-count(w+h)
                              -in_box(x0, x1, y0, y1, s, h)+count(s))
    require(0 <= total <= width*height)
    return total


def verify(n, result):
    a, cuts, eta, flips = result
    require(len(flips) in (0, 2) and len(set(flips)) == len(flips))
    require(all((x-y)%2 == 0 for x, y in zip(eta, phase(cuts), strict=True)))
    w, b = (rectangle(n, n, cuts, eta, flips, colour) for colour in (True, False))
    require(min(w, b) == a)
    return w, b


def select(n, size, rank):
    low, high = 0, n
    while high-low > 1:
        mid = (low+high)//2
        if size(mid) <= rank:
            low = mid
        else:
            high = mid
    require(size(low) <= rank < size(high))
    return low


def queen(n, result, white, rank):
    """Zero-based (row,column) of the zero-based row-major rank after trimming."""
    a, cuts, eta, flips = result
    require(0 <= rank < a and type(rank) is int)
    def area(x, y):
        return rectangle(x, y, cuts, eta, flips, white)
    row = select(n, lambda y: area(n, y), rank)
    col = select(n, lambda x: area(x, row+1)-area(x, row), rank-area(n, row))
    require(line_colours(row, col, cuts, eta, flips) == (int(white),)*4)
    return row, col
