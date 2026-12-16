"""Independent counts via changes of colour on actual line indices."""
from itertools import product
from random import Random
from formula import (F, HALF, raw, vector, geometry, zero, phase, bit, line_colours, sorted_counts,
                     unsorted, exchange, candidate, require)
from algebra import LO, cut
from .projection import reject
from count import quadrant
from algebra import nearest
from .examples import tune


def toggles(start, eta):
    length = int(abs(eta))+2
    return {t for t in range(start-length, start+length)
            if bit(start, t, eta) != int(t < start)}


def transitions(cuts, eta, edits):
    changed = [set(v) for v in edits]
    for i, off in zip((4, 5, 9, 8), eta, strict=True):
        changed[i] ^= toggles(cuts[i], off)
    for positions in ((0,), (1, 2, 3), (4,), (5, 6, 7, 8, 9)):
        events = {cuts[i] for i in positions}
        for i in positions:
            for x in changed[i]:
                events ^= {x, x+1}
        require(len(events)%2 == 1)
        yield tuple(sorted(events))


def signed(board):
    h, c, s, d = board
    result = 0
    for x, y in product(enumerate((0, *c)), enumerate((0, *h))):
        i, a = x
        j, b = y
        for k, z in enumerate(s):
            for t, w in enumerate(d):
                amount = quadrant(z-1-a-b, w-1+a-b)
                result += -amount if (i+j+k+t)%2 else amount
    return result


def actual_counts(n, board):
    opposite = tuple(tuple(end-v for v in reversed(seq))
                     for seq, end in zip(board, (n, n, 2*n-1, 1), strict=True))
    return signed(board), signed(opposite)


def packed_bits(width, events):
    mask = 0
    for i in reversed(events):
        require(0 < i < width)
        mask ^= (1 << i)-1
    return mask


def literal(n, board):
    rows, cols, sums, diffs = board
    ymask = packed_bits(n, rows)
    xmask = packed_bits(n, cols)
    smask = packed_bits(2*n-1, sums)
    # The bit for the raw difference v has index n-1-v.
    dmask = ~packed_bits(2*n-1, tuple(n-d for d in diffs))
    low = (1 << n)-1
    white = black = 0
    for y in range(n):
        s, d = smask >> y, dmask >> (n-1-y)
        if (ymask >> y) & 1:
            white += (xmask & s & d).bit_count()
        else:
            black += (low & ~(xmask | s | d)).bit_count()
    return white, black


def exchanges(n, z, eta):
    score, cuts, flips = candidate(n, z, eta)
    w, b = sorted_counts(n, cuts, eta)
    changes = [()]*10
    words = tuple(transitions(cuts, eta, changes))
    require(actual_counts(n, words) == (w, b))
    dx, dy, _ = exchange(w, b, cuts, eta)
    changes[8 if w>b else 7] = flips
    actual = actual_counts(n, tuple(transitions(cuts, eta, changes)))
    require(actual == (w+dx, b+dy) and min(actual) == score)
    for diff in flips:
        x, y = max(0, -diff), max(0, diff)
        before = line_colours(y, x, cuts, eta)
        after = line_colours(y, x, cuts, eta, flips)
        require(before[-1] == int(diff == flips[0]))
        require(after[-1] == 1-before[-1])
    return score-min(w, b), int(w>b)


def sample(seed, n):
    return tuple(nearest(seed*x-u)+u for x, u in zip(cut(LO)[:9], zero(n), strict=True))+(HALF,)


def random_edits(rng, cuts, eta, size, mandatory):
    offsets = dict(zip((4, 5, 9, 8), eta, strict=True))
    moves, moments = [], []
    for i, cutpoint in enumerate(cuts):
        change, cost = set(), 0
        off = offsets.get(i)
        if mandatory or rng.randrange(3) == 0:
            for j in (0, 1) if off is not None else (0,):
                if not mandatory and rng.randrange(2):
                    continue
                if off is not None:
                    pivot = cutpoint-HALF+(2*j-1)*off
                    a = pivot-1-2*rng.randrange(size)
                    b = pivot+1+2*rng.randrange(size)
                    require(a%2 == b%2 == j)
                else:
                    a = cutpoint-1-rng.randrange(size)
                    b = cutpoint+rng.randrange(size)
                change.update((int(a), int(b)))
                cost += int(b-a)
        moves.append(change)
        moments.append(cost)
    return moves, moments


def verify_case(n, z, eta, rng, size, full):
    cuts = raw(n, z)
    require(vector(n, cuts) == z)
    e = geometry(n, cuts)
    require(100*max(map(abs, eta)) <= e)
    edits, moments = random_edits(rng, cuts, eta, size, full)
    for i, changes in enumerate(edits):
        bound = F(e, 16) if 6 <= i <= 8 else F(e, 100)
        require(all(abs(t+HALF-cuts[i]) <= bound for t in changes))
    words = tuple(transitions(cuts, eta, edits))
    test = unsorted(n, cuts, eta, moments)
    require(test == actual_counts(n, words))
    if full:
        require(test == literal(n, words))
    return sum(map(len, edits))


def main(deep):
    rng = Random(74812)
    wrong = 0
    for exponent in ((15, 23, 60, 210) if deep else (15,)):
        shifts = []
        states = 0
        for residue in range(1, 12, 2):
            n, z = tune(10**exponent, residue)
            cuts = raw(n, z)
            eta = phase(cuts)
            for _ in range(12 if deep else 3):
                changes = tuple(x+2*rng.randint(-2, 2) for x in eta)
                shifts.append(exchanges(n, z, changes))
                states += 1
            wrong += reject(candidate, n, z, (1+eta[0], *eta[1:]))
            wrong += reject(candidate, n+2, z, eta)
            wrong += reject(unsorted, n, cuts, eta, (0,)*8+(1, 0))
        print("[TEST] exchange tests near 10^"+str(exponent), states,
              "improved", sum(x > 0 for x, _ in shifts),
              "upper exchanges", sum(v for x, v in shifts if x))
    count = 200 if deep else 28
    changed = 0
    for i in range(count):
        n = 10**7+2*(i%100)+1
        z = sample(1700+i, n)
        eta = tuple(x+2*rng.randint(-3, 3) for x in phase(raw(n, z)))
        changed += verify_case(n, z, eta, rng, 5, False)
    print("[TEST] irregular boards", count, "line changes", changed, "rejected", wrong)
    if deep:
        n = 42001
        z = sample(157, n)
        edits = verify_case(n, z, phase(raw(n, z)), rng, 1, True)
        print("[TEST] literal board", n, "cells", n*n, "line changes", edits)
