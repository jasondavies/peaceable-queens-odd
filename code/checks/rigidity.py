"""Root bounds, three middle switches, and constants in the inverse estimate."""
from .projection import F, require, reject, band, LO, HI, at, D, P, diff, cut, UNITS
from algebra import params, BASIS, forms, combine


def root(lo, hi):
    require(at(P, lo) < 0 < at(P, hi))
    a, b = band(D, lo, hi)
    require(a > 0 and band(diff(P), lo, hi)[0] > F(84, 1000)*b)
    k = (-1, 46, -119, -20, 121, -26, -1)
    require(band(k, lo, hi)[0] > F(1, 10)*b)
    require(all(max(map(abs, band(row, lo, hi))) < 2*a for row in BASIS))
    lower = band(BASIS[2], lo, hi)[0]-band(BASIS[0], lo, hi)[1]
    upper = band(BASIS[2], lo, hi)[1]-band(BASIS[0], lo, hi)[0]
    require(254*b < 100*lower < 100*upper < 256*a)


def ratios(p1, p2, l, r):
    require(0 < p1 < p2 < F(1, 2) and 0 < l < r)
    q1, q2 = 1-p2, 1-p1
    d1, d2 = q1-p2, q2-p1
    v1, v2 = 2*p1-q2, 2*p2-q1
    k = F(q2*d2, 2*v1)
    allowance = F(1, 4)-F(p2*p2, 4*(1+q1))-F(q2*q2, 4*(1+p1))
    require(allowance-k > F(74, 10000))
    require(2*p2 < F(86, 100) and F(2, 5) < p1 and q2 < F(575, 1000))
    require(min(F(p1, 2), d1, F(v1, 2)) > F(1, 8))
    require(F(16, 100) < F(l, p2) < F(r, p1) < F(17, 100))
    require(F(47, 100) < F(l, d2) < F(r, d1) < F(48, 100))
    require(F(156, 100) < F(q1-2*r, v2) < F(q2-2*l, v1) < F(157, 100))
    require(F(q2, v1) < F(21, 10))
    for t in range(7, 23):
        p, q, _, _, theta, _, _ = params(t)
        h, _, b, _, m, _, _, i, j, _ = cut(t)
        require((2*p-q)*(m+b-h+i+j) == q-2*theta)


def adaptive():
    x1, x2 = F(148, 1000), F(149, 1000)
    y1, y2 = F(14, 100), F(15, 100)
    m, k = F(42, 1000), F(54, 1000)
    require(16*m*x1-k > F(1, 25))
    require(x1-F(25, 10**9) > y1 and x2+F(25, 10**9) < y2)
    rho = F(1, 200)
    require(25*rho < 1)
    require(rho*m*(x1+y1)-rho*rho*(F(1, 2)+5*y2*y2) > F(1, 25000))
    require(k+10*rho*y2 < F(1, 16))
    require(F(1, 25000)-F(1, 80000) > F(1, 40000))
    require(4*79*16**2 > 80000)
    require(169053+79 < 200000)
    require(k*200 < 11 and 11 < 400 and 400**2 < 200000)
    require(400*2 <= 30**2 and 30+2*200 == 430)
    require(14*430+1 < 3*2200)
    require(1 < F(1, 6*x2) < F(1, 6*x1) < 2)


def budgets():
    require(26**2*2000 == 4*338000 and 338000+40 <= 2*200000)
    require(4 <= F(14, 100)*29 and 4*2000 == 8000 and 4*2500 == 100**2)
    require(2+(3*F(575, 1000)-1)*8000+F(40, 200000) < 6000)
    require(6000*5 == 30000 and 6000*8 == 48000)
    require(F(157, 100)*200+F(21, 10)*100 <= 600)
    require(6*101+480 <= 1100)
    require(1100+3*1201+1 <= 4800)
    require(48000+1100*600+3*1201*600 < 3000000)
    # Inverse bound from the difference of the two packed counts.
    require(6100000+414*5000**2+6*2500**2+1 < F(14, 100)*10**12)
    require(F(1, 10**27*10001**5) > F(1, 10**48))
    require(F(1, 10**49)+F(2*10**12, 10**63) < F(1, 10**48))
    require(5*10**5+200000 < 10**6 and 168 == 7*24)
    require(10**13 < F(1, 10**49)*10**63)


def form_cap(index):
    # Sum of absolute values of ordinary monomial coefficients.
    terms = [forms(row)[index] for row in UNITS]
    for i, left in enumerate(UNITS):
        for j in range(i):
            terms.append(forms(combine(left, UNITS[j]))[index]-terms[i]-terms[j])
    return sum(map(abs, terms))


def main():
    p = F(42522410, 10**8)
    theta = F(7112933, 10**8)
    eps = F(1, 10**8)
    root(LO, HI)
    ratios(p, p+eps, theta, theta+eps)
    print("[CERTIFIED] price bounds, 16 switch identities, residual parity margin greater than 4/10000")
    adaptive()
    budgets()
    caps = [form_cap(i) for i in range(2)]
    require(max(caps) <= 207)
    print("[CERTIFIED] adaptive price and inverse budgets, quadratic coefficient sums", *caps)
    bad = reject(root, HI, HI+eps)+reject(root, LO-eps, LO)
    for delta in (-1, 1):
        bad += reject(ratios, p+F(delta, 100), p+eps+F(delta, 100), theta, theta+eps)
        bad += reject(ratios, p, p+eps, theta+F(delta, 100), theta+eps+F(delta, 100))
    print("[CERTIFIED] rejected", bad, "root and switch perturbations")
