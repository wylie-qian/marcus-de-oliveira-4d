# A dimension-independent case of the retained product

Let \(U\) be unitary on any finite index set. Let \(R\) be any set of retained rows, let the row nodes \(a_i\) be arbitrary complex numbers, and suppose that the column nodes \(b_j\) take at most two values. Write \(p_\sigma=\prod_{i\in R}(a_i+b_{\sigma(i)})\) and let \(w_\sigma\) be the real signed determinant weight. Then some permutation \(s\) satisfies \(\operatorname{Re}\sum_\sigma w_\sigma p_\sigma\leq\operatorname{Re} p_s\). This includes every choice of deleted row in the five-dimensional problem. [Lean statement and proof](TwoValueRetained.lean)

To see this, write \(J=\{j:b_j=u\}\) for one of the two column values. The product depends on a permutation only through the row set \(I=\sigma^{-1}(J)\). When \(I\) is attainable its total weight is \(\lvert\det U_{I,J}\rvert^2\), and the weights of all the attainable classes sum to one. The signed expectation is therefore a convex combination of actual product values. The formal lemma \(\mathrm{preimage\_support}\) proves this for any real-valued score on preimages of a single column set. The lemma \(\mathrm{retained\_product}\) applies it to the real part of the retained product. [Minor formula](PairMarginal.lean) · [Two-value application](TwoValueRetained.lean)

Three column values can require tracking two preimages simultaneously. For an explicit five-dimensional example, take
\[
U=\bigl(I_3-\tfrac23\mathbf1\mathbf1^\mathsf{T}\bigr)\oplus I_2,\qquad b=(0,1,2,2,2).
\]
The first block is an orthogonal reflection with determinant \(-1\). The classes fixing column 1 and column 2 separately have mass \(1/9\) each. In their intersection only the identity has a nonzero determinant term, because any nonzero term fixes rows 4 and 5. Its signed weight is \((1/3)^3(-1)=-1/27\). Thus separate nonnegative minor squares can have a negative joint class weight. Extending the argument to the full column spectrum requires additional control of the product values. [Five-dimensional and higher registry statement](https://lefttosolve.com/p/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H2)
