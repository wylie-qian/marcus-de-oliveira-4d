# A joint bound for real row tests

Let \(U\) be unitary, \(w_\sigma\) its real signed determinant weights and \(B_{ij}=|U_{ij}|^2\). For every real matrix \(T=(t_{ij})\),

\[
\left(\sum_\sigma w_\sigma\prod_i t_{i,\sigma(i)}\right)^2
\leq \prod_i\sum_j B_{ij}t_{ij}^2.
\]

The weighted sum is the real part of \(\det(T\circ U)\overline{\det U}\), with \(\circ\) denoting entrywise multiplication. Its square is at most \(|\det(T\circ U)|^2\). Hadamard's inequality bounds the latter by the product of the squared row norms. For a zero row both sides vanish. For nonzero rows the formal proof normalizes them and applies \(\lambda\leq\exp(\lambda-1)\) to the nonnegative eigenvalues of their Gram matrix. Its trace equals the number of rows. Testing with the incidence matrix of one permutation recovers the individual atom-square bound. [Unitary row test](WeightedRowBound.lean) · [Marginal identity](Weights.lean)

For complex entries write \(D(T)=\det(T\circ U)\overline{\det U}\). The weighted sum of the complex permutation products is \((D(T)+\overline{D(\overline T)})/2\). Both terms satisfy the same Hadamard bound. Thus the squared modulus of the weighted sum is at most \(\prod_i\sum_j B_{ij}|t_{ij}|^2\). Multiplying column \(j\) by \(d_j\) multiplies every permutation product by \(\prod_jd_j\), so the estimate holds for all column amplitudes as well. The lifted products in H2 use the four rows \(c,\ 1+c,\ \alpha+\beta c,\ 1\), where \(\alpha,\beta\) represent its real-linear functional. This gives a direct bound on their complex weighted mean. [Complex test and column scaling](WeightedRowBound.lean)

In dimension four this gives a bound using only the 24 matching moduli. If \(p_\sigma=\prod_i A_{i,\sigma(i)}\), then \(\big|\sum_\sigma w_\sigma p_\sigma\big|\le \max_\sigma|p_\sigma|\), for every complex matrix \(A\). After dividing a row by the maximum modulus, the bounded-representative theorem realizes the same normalized products with all entries of modulus at most one. Each row then has weighted squared norm at most one. The zero array is handled separately. If \(p_\sigma-z\) is itself a matching array with moduli at most \(R\), the resulting support bound is \(\sum w_\sigma\Re p_\sigma\le\Re z+R\). [Disk and translated support theorems](MatchingDisk.lean) · [Bounded representatives](ProductCone.lean)

An arbitrary translation need not preserve the matching array, even for actual lifted nodes. Take \(c=(1,2,3,5)\) and \(f(P,Q)=\Re(P+Q)\). The matchings given by the identity, \((12)\), \((34)\) and \((12)(34)\) have products \(12,16,18,24\), respectively. Every matching array satisfies the rectangle identity between these four entries. After translation its two sides differ by \((12-z)(24-z)-(16-z)(18-z)=-2z\). Only the original center works for this rectangle. [Rectangle identity and translation obstruction](MatchingDisk.lean)

For the all-orders relaxed law with denominator \(D=10000\), take

\[
T=\begin{pmatrix}
2&1&3&-2\\
1&2&-2&3\\
1&-3&-5&1\\
3&-1&-1&5
\end{pmatrix}.
\]

The numerator of the weighted sum is \(-38948\). The four numerators of the row second moments are \(18381,18381,21064,21064\). After taking square roots and clearing denominators, the claimed upper bound would require \(389480000\leq387177384\). This fixed law satisfies all 70 block conditions, all 24 individual atom-square conditions and every real assignment-variance inequality. The joint row test supplies a separate exact unitary exclusion. [Integer certificate and strict violation](WeightedRowWitness.lean) · [Relaxed law](RelaxedWitness.lean) · [Variance certificate](AssignmentVariance.md)

The test can use only three retained rows. In one-based indexing take the first row constant \(1\) and the other three rows \((0,3,-3,-2)\), \((0,1,6,1)\) and \((1,0,0,0)\). The last row restricts the mean to the six permutations sending row four to column one. The mean numerator is \(-4359\). The four row numerators are \(10000,13663,11526,1203\), giving the positive cleared squared gap \(5\,606\,851\,860\,000\). Simultaneously relabeling rows and columns by the four translations of the Klein four-group puts the constant row at any prescribed position. Lean checks the constant row, the mean and all four energies for each choice. [All four deleted rows](WeightedRowWitness.lean)

Every test with only two varying rows holds for this same law, for arbitrary real multipliers on the two rows. Write the two row values as random variables in the signed assignment sum. Nonnegativity of every squared real linear combination gives Cauchy–Schwarz for these two variables. The exact assignment-square certificate proves the premise for this law. Three is therefore the least number of varying rows that detects it. [Two-row implication and its specialization](JointTwoRowTests.lean) · [Assignment-square certificate](AssignmentVarianceWitness.lean)

A second law with denominator 100,000 satisfies all 48 tests with one row fixed to a single prescribed column, one constant row and arbitrary multipliers in the other two rows. Each of the 48 associated rational matrices is positive definite by its three leading principal minors. All assignment variances are nonnegative, and all 24 row orders have a relative facet violation. At the displayed spectrum in the checker, the ratio of the signed mean to the facet maximum is \(260205396187/260001200000>1\). Allowing three unrestricted rows detects this law for every constant row. With the first row constant, the other rows are \((9,34,-35,-45),(-11,14,83,10),(-63,9,13,49)\). The cleared squared gap is \(26\,174\,891\,318\,317\,200\,000\,000\). This certificate uses exact rational arithmetic. [Conditional tests and all row orders](JointConditionalWitness.py)

The standard-library checker reconstructs the moments and the weighted sums directly from all 24 permutations.

```sh
python -E -s -B -OO research/MDO4/WeightedRowWitness.py
python -E -s -S -B -OO research/MDO4/JointConditionalWitness.py
```
