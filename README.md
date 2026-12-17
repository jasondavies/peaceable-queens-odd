# Peaceable Queens on Odd Squares

[Jason Davies](mailto:jason@jasondavies.com) · 16 December 2026

[Hexagon 2612.03110](https://hexagonmath.org/2612.03110) · [Paper (PDF)](paper/main.pdf) · [Source](paper/main.tex) · [Exact values and placements](code/answers.txt) · [Guide to the checks](code/README.md)

![Why an odd side costs a linear term: the missing balanced cut and splitting the middle switch](paper/figures/switches.svg)

*Why an odd side costs a linear term (Figure 1 of the paper): half-integer cuts $g \in \mathbb{Z} + \frac12$ miss the zero-loss balanced cut $g=0$ available on even boards (A), while the three zeros $I, J, K$ of the limiting comparison split the difference colour into an essential $B, W, B, W$ pattern (B).*

Let $a(n)$ be the largest common size of two armies of queens on an ordinary
$n\times n$ board with no attacks between colours. For odd $n$,

$$
a(n)=\frac7{48}n^2-c_*n+b_*\sqrt n+O(n^{1/7}),
\qquad c_*=0.00623132461101616\ldots,\quad b_*=-0.00796968773616192\ldots.
$$

**The shortfall from the density bound grows linearly.** The seventh-root
error is sharp in every odd residue class modulo twelve. Both lower-order
coefficients come from the same sextic.

## Verification and scope

This is a computer-assisted mathematical proof with a **partial Lean 4.37.0
formalization**. The written proof supplies the geometric and analytic
reductions, the lattice arguments and the proof of bit complexity.
External Python programs check the finite comparisons with integers,
rationals and outward rational intervals. Lean checks algebraic deductions
and threshold arithmetic with the relevant external inequalities as explicit
hypotheses. There is no end-to-end Lean proof.

The input about general boards is finite stability from
[Paper I, Hexagon 2612.02960v1](https://hexagonmath.org/2612.02960v1).
Section 2 specifies the estimates used. No files from the
[Paper I archive](https://github.com/jasondavies/peaceable-queens-density)
or [Paper II](https://github.com/jasondavies/peaceable-queens-even) are
needed. The lower estimate for the closest approach in Section 8 also uses
Schmidt's Subspace Theorem and is ineffective.

Use Python 3.10 or later with its standard library and Lean 4.37.0 through
elan or on `PATH`. From the repository root run

```sh
python3 -B code/verify.py verify
```

The full replay is single-threaded. It verifies the [SHA-256 manifest](SHA256SUMS),
checks all 274 Lean declarations and their axiom dependencies, runs the finite
comparisons, recomputes both exact records and regenerates the plotted data.
A second check proves the two upper bounds by direct enumeration of small
Cartesian products. Run it alone with `python3 -B code/verify.py verify records`.
`python3 -B code/verify.py fast` runs the shorter suite. The
[guide](code/README.md) lists what each mode covers and how to run one chapter.

## Exact computation

On odd sides $n\ge10^{168}$ the unrestricted problem reduces to nine
independent integer cuts and four parity offsets. Two lattice searches,
in dimensions six and three, compute the value and a compact optimal
placement in time polynomial in the bit length of $n$. A successful
size test certifies individual sides much earlier. For instance,

$$
a(10^{30}+1)=145833333333333333333333333333618768675388983831390752694998.
$$

![Telescopic geometry of the certified optimal odd board n = 10^30 + 1 across three scales](paper/figures/telescopic.svg)

*Three-scale zoom of the certified $n = 10^{30}+1$ optimal placement ([code/answers.txt](code/answers.txt)): (A) macro board scale $O(n)$, indistinguishable from Ainley's four pentagons; (B) $10^{15}\times$ zoom into the centre $(n/2,n/2)$ in units of $10^{14}$, revealing the hidden fifth central Black pentagon ($B_c \approx 2.30 \times 10^{28}$ queens) carved by the shifted cuts $H, B, S$ and the essential middle Black ribbon $[J,K)$ of the $B,W,B,W$ diagonal band; (C) $10^{14}\times$ further zoom ($10^{29}\times$ total) at $H \cap J$ showing single squares and the exact adjacent-diagonal exchange $-308{,}725{,}842{,}004{,}947 \leftrightarrow -308{,}725{,}842{,}004{,}946$, which trims one Black queen here and adds one White queen at the top border ($y=0$) to achieve exact equality $W=B$.*

Both $10^{30}+1$ and $10^{210}+1$ have [complete records](code/answers.txt).
To reproduce a single result, using Python alone, run

```sh
python3 -B code/solve.py 1000000000000000000000000000001
```

The solver checks a returned placement by an independent count of lattice
points in rectangles. Below the uniform range it may decline a side, in
which case it makes no claim about the value. The [guide](code/README.md)
shows how to recover any queen by rank without expanding the board.

## Peaks, gaps and oscillations

Put $T(n)=7n^2/48-c_*n+b_*\sqrt n$,
$\mathcal C=0.621261654485482829522997\ldots$ and $D(n)=T(n)+\mathcal C-a(n)$.
The following limiting assertions hold in **each odd residue modulo twelve**.

* The upper limit of $a(n)-T(n)$ is $\mathcal C$. The minimum of $D(n)$
  on $[N,2N]$ is $N^{-1/5+o(1)}$. For odd $n\ge4\cdot10^{28}$ with
  $D(n)\le1/32$ there are exactly 16 labelled optimal placements. They
  form one orbit under board symmetries and colour exchange. Both armies
  are saturated.
* The proportion with $D(n)/n^{1/7}\le1/64$ on $[2^j,2^{j+1})$ has
  upper limit $0.0282378638641522\ldots$ and lower limit below $0.0282$.
  This event has no natural density. The normalized errors have a limiting
  distribution under logarithmic averaging. Section 9 also proves an
  increment law on scales between $n^{1/28}$ and $n^{1/7}$.
* The aggressor gap [A308632](https://oeis.org/A308632) minus
  [A250000](https://oeis.org/A250000) is at most two for every odd
  $n\ge10^{168}$. The gaps zero, one and two all occur infinitely often.
  Together with the even case in Paper II this proves the eventual form
  of Kamenetsky's conjecture.

The finite value $a(49)=349$ is treated separately in
[The first shortfall in the floor formula for peaceable queens](https://hexagonmath.org/2612.00851v1).

## Building the paper

Run `bash paper/build.sh` with pdfLaTeX, BibTeX, Latin Modern, TikZ and the
packages listed in [main.tex](paper/main.tex). The script starts from clean
inputs, suppresses PDF timestamps and trailer IDs, and requires a final
pass without warnings or overfull or underfull boxes. On the same TeX
installation the build reproduces the checked-in PDF byte for byte.
The figures are TikZ with the numerical samples stored as TeX source.

The manuscript includes a declaration of AI use covering OpenAI Codex
with GPT-6.3-Astra. The companion repository is
[peaceable-queens-odd](https://github.com/jasondavies/peaceable-queens-odd).
