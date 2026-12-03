# Local certificates for the spectral height

For a normalized score \(g\), put \(K=\mathrm{quadratic}(g)\),
\(C=\mathrm{cubic}(g)\) and \(R(t)=\mathrm{indexedQuartic}(t\mathbf1-g)\).
A rank-two realization at height \(t\) satisfies \(3Kt=C\) and \(R(t)=0\).
The first equality is the earlier spectral cubic, and the second comes from
the complementary-minor quartic. [Spectral height](GaleQuarticHeight.lean) · [Indexed quartic on realized scores](GaleIndexedGap.lean)

The Lean theorem `of_section_identity` uses a number \(z\ne 0\) and a
multiplier \(Z\) with

\[
3K R(t)+z=(3Kt-C)Z(t) \qquad\text{for every real }t.
\]

Substitution of the two necessary equations gives \(z=0\). This argument also
applies when \(K=C=0\). The theorem `canonical_budget` accepts these checks
on strict unitary budgets with at most six positive axes, and also accepts a
direct exclusion of the same rank-two realization. The theorems `originalH2`
and `four` give the two original implications from that explicit `LocalCases`
premise. [Local implications and proofs](GaleLocalHeight.lean)

For the computed polynomial section \(q\), take \(z=72\ell q\) with
\(\ell=-1-x_1-x_{11}-x_{12}\) on the canonical cone. Write \(k=K/2,\ h=C/6\)
and \(R(t)=A+tB+t^2kD+t^3k^2E\). Long division in the height gives

\[
Z(t)= B+hD+h^2E + t(kD+khE) + t^2 k^2 E.
\]

The integer-polynomial replay checks each of the four height coefficients,
all 276 canonical support representatives, the independent determinant digest
of their \(q\)'s, and the 216 stored Lean section tables at their supplied
representatives. The three coefficients of \(Z\) have total degrees at most
7, 6 and 5 in the physical variables. Their largest term counts over the 276
representatives are 1,197, 662 and 249. The multiplier lists have SHA-256
`580d1b618674b2f989387076cf954d69c4967675903c8934e375310d899b7db9`.
[Exact replay](GaleLocalHeight.py) · [Independent signed determinant tables](GaleMatchingPolynomial.md)

The generic implication is kernel-checked. A compact Lean verification of the
polynomial identities at every point of the sections and the associated
nonzero or direct exclusion checks is still needed to supply `LocalCases`
through this route. The existing unconditional modular proof supplies the
canonical unitary budget by a separate finite argument. [Unconditional branch and official checker results](OriginalEntries.md)

The Lean expressions `squaredMoment`, `cubedMoment` and `octic` calculate
the original \(K,C,R\) from any homogeneous linear expressions for the 105
matching coordinates. Their evaluation theorems hold over every commutative
ring. The `eval_shifted` theorem gives the coordinates at a variable height.
These results connect the packed homogeneous identity checker to the actual
spectral equations. [Circuit and evaluation theorems](GaleSectionCircuit.lean) · [Packed homogeneous checker](GalePackedHomogeneous.lean)

For each of the thirteen physical axes and every real coordinate \(x\ge 0\),
`height_obstruction` proves that the normalized score has no rank-two
realization. On axis \(a\), the checked degree-ten identity has residue
\(-72(1+x)^{p_a}\), where the exponents in axis order are
\((1,2,1,3,3,3,3,2,2,2,2,3,3)\). This residue is strictly negative even at
the common origin. The theorem `of_card_le_one` applies the result to every
nonnegative vector with at most one positive coordinate. Checking all thirteen
identities in the pinned Lean kernel took 123.1 seconds with the dependencies
already built. [All-axis proof](GaleOneAxis.lean)

For six physical coordinates and one homogenizing coordinate, four integer
weight rows isolate all 8,008 degree-ten monomials. A monomial is isolated in
a row when its weighted exponent differs from that of every other monomial.
The numbers still needing a row are 1,223, 158, 16 and 0 after the four
successive projections. The largest weight is 2,500, and each row gives the
homogenizing variable weight zero. Lean computes both the occupied exponents
and the exponents attained more than once. Adding a variable of weight
\(v\) at degree \(d\) joins the previous degree-\(d\) set with the
current degree-\((d-1)\) set shifted by \(v\); their intersection contributes
to the repeated exponents. The fixed kernel checked the counting theorem in
25.62 seconds and all four weight rows together in 32.22 seconds. Comparing
two degree-ten expressions at these four encoded points, with the checked
coefficient-mass bound, proves equality at every real point. Each particular
section still needs those integer comparisons. [Counting proof](GaleWeightCounts.lean) · [Four weight rows](GaleSectionWeights.lean) · [Independent count](GaleSectionWeights.py)

For row 34, with axis order \((0,1,3,7,9,11)\), the four integer checks
establish \(F=-12\cdot12^{10}\ell q\) at all six real coordinates; \(q\)
is the original 363-term table. Every genuine normalized rank-two gap has
\(F=0\), and its selected matching \(\ell\) is strictly negative throughout
the nonnegative orthant. A realized gap would therefore have \(q=0\).
The existing projected sign certificate gives \(q>0\) throughout the strict
unitary budget, including its supported faces. The new `budgetOn` theorem
combines these facts. Its `budgetOn_relabel` corollary transports the result
by any of the 24 physical stabilizer elements. The four checks and the
coefficient-mass bound took 48.37 seconds, the all-real identity 25.61 seconds,
and the budget and transport module 28.97 seconds, each on the pinned kernel
with compiled imports. [Six-variable identity](GaleNumeratorSectionRow34.lean) · [Transfer from a signed section](GaleNumeratorBudget.lean) · [Budget for the section](GaleRow34Budget.lean) · [Existing projected sign](CompactCheckedProjected1.lean)

Ten of the 103 residual six-axis tables have positive coefficients and
constant one. Each of the other 93 takes a strictly negative value at one of
eight explicit points with all six coordinates positive. All 103 have value
one at the origin, so each of the 93 has a root on such an open ray. In
particular, row 34 at \((4,16,4,1,16,1)\) gives \(-1{,}864{,}512\);
its projected strict unitary budget excludes that point. These exact signs
locate the limitation of trying to certify positivity over the entire
orthant. [Integer checks on the original tables](GaleOrthantWitnesses.py)

From the repository root, using its pinned Lean installation and Python with
`python-flint==0.9.0`, run

```sh
python -B research/MDO4/verify.py --lean-only GaleLocalHeight
python -B research/MDO4/verify.py --lean-only GaleSectionCircuit
python -B research/MDO4/verify.py --lean-only GaleOneAxis
python -B research/MDO4/verify.py --lean-only GaleSectionWeights
python -B research/MDO4/verify.py --lean-only GaleRow34Budget
python -B -OO research/MDO4/GaleSectionWeights.py
python -B -OO research/MDO4/GaleOrthantWitnesses.py
python -B -OO research/MDO4/GaleLocalHeight.py
```
