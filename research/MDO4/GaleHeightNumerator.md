# Height numerator in the original matching coordinates

For a Fourier vector \(u\), let \(g_0=\operatorname{chart}(u)\), \(k=\operatorname{quadratic}(g_0)/2\), \(h=\operatorname{cubic}(g_0)/6\), and \(\ell=\operatorname{extend}(g_0)_2\). The indexed quartic of \(t\mathbf 1-g_0\) has the form

\[
A+tB+t^2 kD+t^3 k^2E,\qquad D=24kS-48\ell T,\qquad E=-24\ell.
\]

`chartNumerator` computes \(F=kA+hB+h^2D+h^3E\) using integer coefficients. At a height satisfying \(h=kt\), `chartNumerator_eq_mul_quartic` identifies \(F\) with \(k\) times the original indexed quartic at that height. This identity holds at \(k=0\) and at \(\ell=0\).

For arbitrary matching coordinates \(g\), the integral inverse gives a constant \(s\) and a Fourier vector \(v\) satisfying \(12g=s\mathbf 1+\operatorname{chart}(v)\). `numerator g` is the evaluation of `chartNumerator` at \(v\). The unscaled Fourier vector is \(v/12\) and the corresponding height is \(t-s/12\). The original cubic and quartic equations give the two equations at that height. The resulting vanishing theorem for every rank-at-most-two realization is `numerator_zero_of_rank_two`.

`numerator_eq_scaled` records the exact scaling factor \(12^{10}=61{,}917{,}364{,}224\). `numerator_add_constant` gives invariance under a common shift of the fourteen coordinates. `eval_polynomial` connects this evaluator to the integer multivariable polynomial. `polynomial_degree_eq` gives total degree ten using homogeneity and the nonzero integer evaluation at \(g=e_0+e_6\).

In the thirteen Fourier variables, an exact `python-flint` 0.9.0 expansion gives 14,631 nonzero terms, all of degree ten. The largest absolute coefficient is 26,112 and the coefficient gcd is 768. A compact JSON list of coefficient and exponent rows takes 486,970 bytes. The Lean evaluator uses the two lower quartic coefficients and the factored higher coefficients directly.

With `python-flint` installed, run the following Python code from the repository root to reproduce the expansion and the term count. The existing `GaleHeightFactors.py` also checks the height coefficient identities in all thirteen variables.

```python
import json
import math
import sys

sys.path.insert(0, "research/MDO4")
from GaleHeightFactors import factors
from GaleMatchingPolynomial import fourier_basis, height_coefficients, signed_polynomial

basis = fourier_basis()
k, h, ell, (a, b, _, _) = height_coefficients(basis)
_, _, _, s, t, _ = factors(k.context())
f = k*a + h*b + h**2*(24*k*s-48*ell*t) - 24*ell*h**3
q, _ = signed_polynomial(basis)
if f != -12*ell*q:
    raise ValueError("height numerator")
rows = [(tuple(map(int, m)), int(c)) for m, c in f.to_dict().items()]
print(len(rows), {sum(m) for m, _ in rows}, max(abs(c) for _, c in rows))
print(math.gcd(*(c for _, c in rows)))
print(len(json.dumps([[c, *m] for m, c in rows], separators=(",", ":"))))
```
