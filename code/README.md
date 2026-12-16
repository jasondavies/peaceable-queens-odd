# Verification and scope

The proof combines a written argument, external finite checks in Python and
a partial Lean 4.37.0 formalization. The checks here do not constitute an
end-to-end Lean proof. The manuscript proves the reductions from boards, the
bounds on the searches, the counting and the limit arguments. The earlier
finite stability theorem and Schmidt's Subspace Theorem are used as stated
in Sections 2 and 8.

## Running the checks

Run from the repository root. All calculations use one thread. Python 3.10+
needs no third-party packages. Only the `lean` chapter needs Lean.

```sh
python3 -B code/verify.py verify
python3 -B code/verify.py fast
python3 -B code/verify.py verify records
python3 -B code/verify.py verify solver peaks
python3 -B code/verify.py verify lean
```

Each command first checks `SHA256SUMS`, including the inventory of code,
Lean and paper files. The second argument and any following arguments select
chapters. Without a selection both modes run all eight chapters. The full
`verify` mode is the reference replay. Use `fast` for a shorter diagnostic run.
No precomputed search tree or downloaded certificate enters either search.

| Chapter | Paper | Main checks in both modes | Additional work in `verify` |
|---|---|---|---|
| `lean` | 2–9 | All seven core files and their axiom reports | Same |
| `switches` | 2–3 | Line margins, window vertices, moment identities, both signs of the central integral | Literal boards, perturbations, signed changes and section counts |
| `inverse` | 4–6 | Matrix pivots, polynomial identities, derivative bounds, sextic field basis, spacing, switch ranges and explicit thresholds | Same |
| `program` | 5, 7 | Offset classes, exchange arithmetic, lift identities, parity forms, sampled irregular switches | Larger exchanges, literal count at side 42001, comparisons before and after lift rounding |
| `solver` | 7 | Sextic and cubic bounds, both exact records, small ellipsoids, parity optima and rectangle checks | More enumeration tests, translated quadrics, progressions and searches through an 841-digit side |
| `records` | 7 | Both lower bounds by quadrant counts and both upper bounds by direct boxes | Reject both false upper bounds one below the answer |
| `peaks` | 8 | Transverse form, index 2016, eight winning classes, $20^4$ offset tests, nine shifts and examples | Independent label reconstruction, more witnesses, backward steps and both figures |
| `oscillations` | 9 | Multiplication matrix, discriminant, volume, packing and overlap | Same |

The finite bounds are deterministic. The sample tests use fixed seeds and
are checks on implementations, never a premise for an assertion about all
boards. In particular, enumerating a few ellipsoids by brute force tests the
recursion. Its proof of exhaustiveness is in Section 7. No statistic from
the sample boards enters a theorem.

### Where to look

* [margins.py](checks/margins.py) verifies the line comparisons of Section 2.
  [integral.py](checks/integral.py) starts with 75 parameter intervals for
  each sign. It subdivides until the integer upper sums pass. There are no
  stored subdivision leaves.
* [ray.py](checks/ray.py), [rigidity.py](checks/rigidity.py) and
  [ranges.py](checks/ranges.py) implement the sign and range checks.
  [projection.py](checks/projection.py) recovers the field basis and
  coefficients of multiplication by the sextic root.
* [identities.py](checks/identities.py) checks the two square completions.
  [search.py](checks/search.py) tests positivity at the prices used by the
  solver and the cubic formulas.
* [transverse.py](checks/transverse.py) implements rational enclosures of
  the peak constants. [labels.py](checks/labels.py) enumerates the discrete
  costs at both price endpoints. [witness.py](checks/witness.py) reconstructs
  placements. [figures.py](checks/figures.py) computes the switch zeros
  and plot vertices in Figure 1. It obtains all 129 distinct
  sides in Figure 2 using the exact algorithm and compares the TeX data
  byte for byte.
* [geometry.py](checks/geometry.py) checks the determinant and cap constants.
  [caps.py](checks/caps.py) tests a unimodular basis, exhausts $3^6$ tuples
  and checks the two endpoint bounds and the polynomial integral for overlap.

[proof_audit.py](../lean/proof_audit.py) sends each standalone Lean file to
the pinned compiler with warnings fatal and queries `#print axioms` for every
definition and theorem. Only `propext`, `Classical.choice` and `Quot.sound`
are allowed. No file imports Mathlib or other modules. Finite inequalities
needed by Lean are explicit hypotheses unless proved in Lean itself. There
is no automatic translation from Python to Lean.
In particular, `Solver.dualInterval` and `Solver.integerBox` check the
scalar inequalities for the direct verification below. The matrix arithmetic
and the enumeration of tuples remain external.

## Using the exact solver

From the root, give the decimal expansion of one odd side to [solve.py](solve.py).

```sh
python3 -B code/solve.py 1000000000000000000000000000001
python3 -B code/solve.py "$(python3 -c 'print(10**210+1)')"
```

The uniform theorem applies to every odd $n\ge10^{168}$. At a smaller side
the solver only returns a result after a successful pass satisfying the size
test in Section 7. A failure to meet that test leaves the side undecided.
The solver returns one representative, without counting all optima.

[project.py](project.py) locates the first lattice in the six projected
coordinates. [normal.py](normal.py) rounds the three remaining lifts for
each of four parity choices. [parity.py](parity.py) searches the second
lattice in three coordinates and rounds the fourth offset. Both enumerations
use [ellipsoid.py](ellipsoid.py) with integer arithmetic and checked exact
division. [formula.py](formula.py) recovers the cuts and performs the
balancing exchange. Nine cuts are independent because $g=1/2$ fixes $S$.
The printed order is $H,A,B_1,C,S,L,I,J,K,R$ and the offsets are in order
$S,L,R,K$. Exchanged labels use the difference row minus column.

[count.py](count.py) recounts the two agreement sets from the raw thresholds,
using four parity classes and translated quadrant sums. Keep the first
$a(n)$ agreements of each colour in row-major order. All indices and ranks
are zero-based. For example, run this from the `code` directory.

```python
from solve import optimum
from count import verify, queen

n = 10**30 + 1
result = optimum(n)
size, cuts, offsets, exchanged = result
print(size, verify(n, result))
print(queen(n, result, True, 0))          # first white queen (row, column)
print(queen(n, result, False, size - 1))  # last black queen
```

[answers.txt](answers.txt) contains both exact search records. The `solver`
chapter reruns the searches and compares the complete output with this file.
The `records` chapter reads the two placements, verifies the
counts and excludes the next integer. It rebuilds the quadratic forms by
finite differences of the score formulas. For an ellipsoid it takes a
suggested integer basis and checks its integral dual. Cauchy–Schwarz then
bounds each basis coefficient separately. [records.py](checks/records.py)
tests every tuple of the resulting Cartesian product, including the corners
outside the ellipsoid. Neither the recursion nor the stopping rules of the
solver are used. Both methods share the mathematical reductions, the basic
rational arithmetic and the formulas for the counts.

In full mode the direct check also tests the next lower proposed answer.
It must find a score that contradicts each of the two false upper bounds.
The displayed interval for $E(n)$ includes the lower endpoint and excludes
the upper.
