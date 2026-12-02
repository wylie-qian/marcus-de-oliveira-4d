# Packed coefficient signs

`PackedSignCertificate.nonneg_coeff_of_box` checks the sign of every
coefficient of an integer polynomial with individual degree bounds
`d i`. A monomial with exponents `a i` has address
`a₀ + (d₀+1)*(a₁ + (d₁+1)*(...))`. The address is injective on the degree
box. Evaluating each variable at the corresponding power of `B` puts
its coefficient in the addressed base-`B` block.

Choose `B = 2^(w+1)` with each coefficient strictly between `-2^w` and
`2^w`. The mask `M` places `2^w` in every block of the degree box. Adding
`M` to the signed evaluation shifts every block into `[0,B)` without a
carry. A block's high bit is set exactly when its original coefficient
is nonnegative. The equality `(evaluation+M) &&& M = M` therefore tests
all signs together. The construction uses binary shifts to form the
large place values and the mask.

`SectionExpression.checkNonnegative` supplies the degree box and an
absolute coefficient sum bound from the factored expression. Its
soundness theorem `monotone_of_checkNonnegative` gives componentwise
monotonicity on the nonnegative orthant. A chart can establish strict
positivity by comparing with a strictly positive face after setting an
appropriate chart parameter to zero.
