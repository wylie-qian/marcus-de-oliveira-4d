# The six-axis section with two singleton costs

`SixTwoSingletonBernstein.evaluate_pos` proves strict positivity of
`SixSectionData.terms 21` on the canonical budget of a complex unitary. The
ordinary axes are `(0,1,3,4,9,10)` in coefficient order `(a,b,c,d,f,g)`.

Principal compression removes `b` and leaves `(a,C,D,F,G)`, where
`u = 1 - a*b > 0` and `(c,d,f,g) = u*(C,D,F,G)`. Write `q = (1+g)P` for
the integer section polynomial. For `a > 0`, the checked identity is

```text
a * P(a,(1-u)/a,u*C,u*D,u*F,u*G)
  = u * Σ[j=0..7] P_j(a,C,D,F,G) * u^j * (1-u)^(7-j).
```

For each middle coefficient, a positive integer multiple equals a
nonnegative remainder plus a sum of nonnegative multiples of the generators. The
remaining rows have nonnegative coefficients or a factor inherited from a
positive lower-dimensional section. The last row equals `a*(1+C)*(1+D)`
times that lower-dimensional factor, so the sum is strict for every `u > 0`.
At `a = 0` the original section restricts to five-axis section 46 after a
checked relabeling.

The shifted crossed-minor generators use the DFF bound after clipping the
second crossed-minor root at either or both singleton roots. If a clip
changes the root, the associated DCF bound recovers the DFF inequality at
the clipped root. Each selected singleton coefficient may then be added to
the second crossed coefficient while keeping the cost within the strict
unitary budget.

`SixTwoSingletonData.py` regenerates the integer tables from the matching
determinant sections and `six-two-singletons.json`. Lean checks their
identities and signs by exact arithmetic, including the relabeled lower
sections and denominators cleared in the compression.
