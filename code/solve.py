"""Exact values and optimizing cuts for sufficiently large odd sides."""
from argparse import ArgumentParser
from collections import Counter
import sys
from ellipsoid import require
from parity import search
from project import start, data, projections, seventh, mix, LEFT, HALF
from normal import branches, base, balance
from count import verify


class OutsideRange(ValueError):
    """The side or the required loss is beyond the applicable size test."""


def attempt(n, start_data, coeff, loss, stats):
    t, x0, p = start_data
    goal = t-loss
    u = loss+200002
    best = None
    options = sorted(projections(n, x0, p, coeff, goal, u, stats), reverse=True)
    stats["six_retained"] += len(options)
    for top, x in options:
        if top < goal:
            break
        for z, ph in branches(n, x):
            pair = base(n, z)
            if min(mix(pair, LEFT), mix(pair, HALF)) < goal:
                continue
            stats["phases"] += 1
            trial = search(pair, ph, goal, stats)
            if trial is not None:
                score, y = trial
                require(score >= goal)
                best = score, z, y
                goal = score+1
    if best is None:
        return None
    score, z, y = best
    result = balance(n, z, y)
    require(result[0] == score)
    verify(n, result)
    return result


def optimum(n, stats=None):
    """Return (a(n), cuts, parity offsets, flipped labels), or raise outside the proof range."""
    if type(n) is not int or n%2 != 1 or n < (10**9*200002)**2:
        raise OutsideRange("requires an odd side at least (10^9 * 200002)^2")
    if stats is None:
        stats = Counter()
    t, x0, p = state = start(n)
    coeff = data(n, x0, p)
    size = seventh(n)
    loss = max(1, size//20)
    while n >= (10**9*(loss+200002))**2:
        stats["six_passes"] += 1
        result = attempt(n, state, coeff, loss, stats)
        if result is not None:
            return result
        loss *= 2
    raise OutsideRange("no pass succeeded within the size test, so the value is undecided")


def show(n):
    stats = Counter()
    a, cuts, eta, flips = optimum(n, stats)
    t = start(n)[0]
    print("[CERTIFIED] n", n)
    print("[CERTIFIED] a(n)", a)
    print("[CERTIFIED] H A B C S L I J K R", *cuts)
    print("[CERTIFIED] eta_S eta_L eta_R eta_K", *eta)
    print("[CERTIFIED] exchanged difference labels", *(flips or ("none",)))
    print("[CERTIFIED] E(n) between", t-a, "and", t+2-a)
    print("[CERTIFIED] lattice search", *sorted(stats.items()))


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="odd side in decimal, guaranteed from 10^168")
    args = parser.parse_args()
    try:
        show(args.n)
    except OutsideRange as error:
        parser.error(str(error))
