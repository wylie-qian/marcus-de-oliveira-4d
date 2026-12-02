# Rank-two permutation-product support

For a complex \(4\times4\) matrix \(A\), let \(s_A(\sigma)=\operatorname{Re}\prod_i A_{i,\sigma(i)}\)
for the 24 permutations \(\sigma\). For a unitary \(U\), use the signed real determinant
weights \(w_U\) from [Weights.lean](Weights.lean). `RankTwoSupport.Universal` asks for
\[
\sum_\sigma w_U(\sigma)s_A(\sigma)\;\leq\;\max_\sigma s_A(\sigma)
\]
for every \(U\) and every \(A\) with rank at most two. `HasSupport` expresses the bound
by existence of a witness among the 24 vertices.

For the forward implication, choose the retained rows \(0,1,2\) and the omitted row \(3\)
under an index equivalence for each four-element type. Simultaneously reindexing rows and
columns preserves the weights under permutation conjugation. Write the real-linear
functional as \(f(P,Q)=\operatorname{Re}(\alpha P+\beta Q)\). For nodes \(c_j\), the
matrix with column \((c_j,1+c_j,\alpha+\beta c_j,1)^\mathsf{T}\) has rank at most two.
Its permutation scores are exactly the lifted scores tested in H2. This construction
fixes the row choice before the nodes and functional. `remaining_H2_of_universal` gives
the original H2, and `four_of_universal` composes with the accepted H1 through
[Closure.lean](Closure.lean).

For the converse, the four-dimensional parent gives the complex convex-hull statement
for all products \(\prod_i(x_i+y_{\sigma(i)})\) by the existing erased-row lemma. Factor
\(A=LR\) with inner dimension two using a basis of its column space. If a column of
\(R\) vanishes, every permutation product is zero. Otherwise choose \(t\in\mathbb C\)
outside a finite set so that \(r_j=R_{1j}+tR_{0j}\ne0\) for every \(j\). Then
\(A_{ij}=r_j(a_i+b_i c_j)\), where \(a_i=L_{i1}\), \(b_i=L_{i0}-tL_{i1}\), and
\(c_j=R_{0j}/r_j\). For nonzero \(b_i\), the common factor
\((\prod_j r_j)(\prod_i b_i)\) can be absorbed into the real-linear functional on the
complex convex hull. Adding a common perturbation to the \(b_i\) avoids a finite set
of exceptional values. The real support condition is closed because it is a finite union
of closed inequalities, so the bound also holds at zero perturbation.

[RankTwoSupport.lean](RankTwoSupport.lean) proves `remaining_H2_iff_universal` and
`four_iff_universal`. It depends on `MDO4.Closure` and Mathlib's matrix rank API.
