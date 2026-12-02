# Exact integer determinants in Lean

`ExactDeterminant.evaluate` accepts a square integer matrix of any size.
It stores the entries in fixed-length vectors and reduces the matrix by
pivoted fraction-free elimination. `evaluate_eq_det` identifies the result
with `Matrix.det`. `map_evaluate_eq_det` maps the result along any ring
homomorphism from the integers to a commutative ring. A closed integer
determinant can be checked by rewriting with `← evaluate_eq_det` and
running `decide +kernel`.

The empty determinant is one, and the one-entry determinant is its
entry. At larger sizes, a row swap moves a nonzero entry of the first
column to the pivot position. An all-zero column gives determinant zero.
With the pivot at the top, write the matrix as
\(\begin{pmatrix}p&b\\c&D\end{pmatrix}\), with \(D\) of size \(m\).
Multiplication on the left by
\(\begin{pmatrix}1&0\\-c&pI\end{pmatrix}\) gives the numerator
\(N=pD-cb\), so \(\det N=p^{m-1}\det A\) for the pivoted matrix \(A\).
An entrywise remainder check selects the preceding pivot as a divisor
\(d\) of \(N\) when possible and selects \(d=1\) otherwise. The algorithm
recurses on \(B=N/d\), restores the sign of the row swap, and uses
\[
\det A=\frac{d^m\det B}{p^{m-1}}.
\]
This division is exact by the determinant identity. The correctness proof
covers zero columns, row swaps, signed pivots, and either divisor branch.

`evaluateFast` uses the same entrywise checks and carries the last signed
pivot through the recursion. On a subproblem of size \(n\) with preceding
pivot \(d\), the determinant is \(d^{n-1}\) times the returned pivot.
The powers telescope by the same numerator identity at each step.
The implementation uses `evaluate` if a division fails the exactness
check. `evaluateFast_eq_det` proves correctness for every integer matrix.

The module computes the reference \(14\times14\) Hessian determinant
\(\det H(\mathbf1-e)=-4\) by `decide +kernel`. It also computes
\(-8226356490141696\) for the cleared Hessian
\(C(g)H(\mathbf1)-3K(g)H(g)\) at \(g=e+T_0+2T_3+3T_9\).
Both computations use the same evaluator on their original integer
entries. [Lean evaluator and proofs](ExactDeterminant.lean)
