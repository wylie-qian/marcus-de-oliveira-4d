# Three principal blocks with two singleton costs

Six-axis section 2 has axes `(0,1,2,3,4,9)`. Write the six coefficients as
`(a,b,c,d,e,f)`. A genuine unitary budget gives the two principal cost bounds
and the two compatible DCF inequalities with first principal coefficient
`a` and crossed coefficient `f`.

For `a ≥ 1`, merging `d,e` gives the harmonic bound
`a*(b+c+(d+e)*f/(d+e+f)) < 1`. The corresponding Laurent chart uses the
ratios `a*b/u`, `a*c/u`, `(d+e)/f` and `d/e`, where `u = 1-a*(b+c)`.
The packed coefficient check proves monotonicity of its cleared numerator.
Setting its harmonic parameter to zero gives the positive three-principal
restriction.

For `a < 1`, the physical symmetry orders `c ≤ b` and `e ≤ d`. The
principal projection has four charts under this ordering. After removing
the costs of `b,c`, the unitary budget holds for `(a,D,E,F)`, with
`(D,E,F)=(d,e,f)/u`. The shifted CCF inequality is
`(1+D)*(1+E+a)+F*(1-D*(E+a)) > 0`. Each principal chart combines with
three CCF charts, selected by `D*(E+a) ≤ 1`, by `D*(E+a) > 1` and `E < 1`,
or by `D*(E+a) > 1` and `E ≥ 1`. The first chart includes equality.

The clearing factors have integer coefficients and stay positive when
the crossed parameter is zero. The numerator has degree two in that
parameter. Its constant value is the positive five-axis restriction.
The two remaining coefficients are checked separately with the original
signed section table. In the low-product region their degree bounds
permit direct five-variable sign masks. In the high-product regions,
integer interpolation first separates the degree-five singleton parameter.
Only three named factors depend on that parameter. Their powers are
constant within each group of original singleton and crossed exponents,
so the remaining four-variable factors are evaluated once per group.
Lean's integer kernel checks each resulting coefficient without an
expanded coefficient table. The low-product region uses eight masks.
The two high-product regions use \(8\cdot2\cdot6=96\) smaller masks.
The masks allow zero chart parameters and zero polynomial coefficients.
Strict positivity comes from the crossed face.

[Packed sign criterion](PackedSignCertificate.md)

[Sliced sign criterion](PackedSignSlicing.md)
