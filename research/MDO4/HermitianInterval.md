# Finite Hermitian determinant interval

For any finite index type, real lists \(x,y\), and complex unitary \(U\),
`HermitianInterval.exists_perm_bounds` gives permutations whose products bound
\(\det(D_x+UD_yU^*)\) on both sides, where \(D_x=\operatorname{diag}(x)\)
and a permutation product is \(\prod_i(x_i+y_{\sigma(i)})\). The determinant
is real because the matrix is Hermitian. This is Fiedler's determinant bound
specialized to prescribed real diagonal spectra. [Fiedler](https://doi.org/10.1090/S0002-9939-1971-0286814-1)

For a nonsingular extremum, absorb the optimizing unitary into the second
summand \(B\) and put \(C=A+B\). For each skew-adjoint \(K\), the orbit curve
\(A+\exp(tK)B\exp(-tK)\) has derivative \(KB-BK\) at zero. Jacobi's formula
and cyclicity of the trace give the derivative
\(\det(C)\operatorname{tr}((BC^{-1}-C^{-1}B)K)\).
Taking \(K=(BC^{-1}-C^{-1}B)^*\) makes the trace a squared Frobenius norm.
Stationarity and the nonzero determinant therefore give \(AB=BA\).
For a simple first spectrum, \(B\) is diagonal in the basis of \(A\). A
nonzero Leibniz term of the optimizing unitary then pairs the diagonal
entries of \(B\) with \(y\). [Orbit extremum argument](https://webhome.auburn.edu/~tamtiny/Det12.pdf)

The unitary group is compact, so the signed determinant attains a maximum
for either sign. In a strict violation with a simple first spectrum, the
signed maximizing determinant must be zero and all signed permutation
products must be negative. Diagonal perturbations in a small open box
preserve the simple spectrum and those strict inequalities. The determinant
is affine in each diagonal entry. If it has a one-sided bound at zero on
such a box, midpoint identities propagate zero to the entire box by
varying one coordinate at a time. A common diagonal shift gives a monic
characteristic polynomial, which cannot vanish on an open interval.
Thus some small diagonal perturbation gives a strictly positive signed
determinant, whose maximum on the new orbit is a nonsingular extremum.
This contradicts the negative permutation products. Simple spectra are
dense, and the support condition is a finite union of closed inequalities,
so repeated spectra satisfy the same bound.

`HermitianInterval.weighted_permProduct_eq_orbitDet` expands
\(\det(D_x U+U D_y)\det(U^*)\) to identify the Hermitian determinant with
the signed weighted mean. `HermitianInterval.exists_weighted_perm_bounds`
states the interval directly for the weights from [Weights.lean](Weights.lean).

`HermitianInterval.exists_factored_perm_bounds` applies the interval to any
real factorization \(LR\) of inner dimension two. A zero factor row or column
makes every permutation product zero. Otherwise one real parameter avoids
finitely many values and expresses each entry as \(b_i r_j(x_i+y_j)\).
The common factor \((\prod_i b_i)(\prod_j r_j)\) scales the two endpoints,
with their order determined by its sign. `exists_real_matrix_perm_bounds`
uses a real column-space basis to obtain the factorization for any real
matrix of rank at most two. `exists_real_entry_perm_bounds` takes a complex
matrix with vanishing imaginary parts and a complex rank bound. The proof
compares the real and complex ranks by splitting any complex relation among
real basis vectors into its real and imaginary parts.
[Lean proof](HermitianInterval.lean)
