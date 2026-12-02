# Reducing support to at least six maximizing permutations

The four-dimensional lifted support problem is equivalent to its restriction
to directions with at least six maximizing permutations. In particular,
every strict violation with at most five maximizers can be moved to one
with more maximizers at finite spectral nodes, with the same unitary and
the same positive excess. This covers every four-contact pattern, including
the Klein four group and its translates.

Write the complex permutation scores as
\[
z_\sigma(c,\alpha,\beta)
=c_{\sigma(0)}(1+c_{\sigma(1)})(\alpha+\beta c_{\sigma(2)}),
\qquad (c,\alpha,\beta)\in\mathbb C^6.
\]
Their real parts are the lifted values of an arbitrary real linear
functional on \((P,Q)\). Conversely any \(\alpha,\beta\) give such a
functional \((P,Q)\mapsto\Re(\alpha P+\beta Q)\).

## Recovering the parameters from score differences

At every input with distinct \(c_i\) and a nonzero pair \((\alpha,\beta)\),
the complete complex score differences have a singleton fiber. Let
\((d,\alpha',\beta')\) have all the same differences. Three swaps, with all
displayed indices distinct, give respectively
\[
\begin{aligned}
(\alpha-\beta)c_i(c_j-c_k)&=(\alpha'-\beta')d_i(d_j-d_k),\\
\alpha(1+c_i)(c_j-c_k)&=\alpha'(1+d_i)(d_j-d_k),\\
\beta c_i(1+c_j)(c_k-c_l)&=\beta'd_i(1+d_j)(d_k-d_l).
\end{aligned}
\]

When \(\alpha-\beta\ne0\), the first identity forces distinct \(d_j\), since
for any pair \(j,k\) at least one of the two complementary \(c_i\) is
nonzero. The primed coefficient is also nonzero. To compare any two
coordinates \(i,i'\), use their common complementary pair \(j,k\) in that
identity and eliminate both difference factors. This gives
\(c_i d_{i'}=c_{i'}d_i\) for every pair. Taking a nonzero coordinate shows
\(d_i=r c_i\) for a common nonzero \(r\). In the same way, when \(\alpha\ne0\),
the second identity gives distinct \(d_i\) and \(1+d_i=s(1+c_i)\) with
\(s\ne0\). When both identities apply, their combination at any two
distinct coordinates gives \(r=s=1\).

If \(\alpha=0\) and \(\beta\ne0\), the first identity still gives \(d=r c\),
the second forces \(\alpha'=0\), and the first gives \(\beta'r^2=\beta\).
For each \(j\), choose \(i\ne j\) with \(c_i\ne0\) and use the remaining
\(k,l\) in the third identity. Cancelling the common factors gives
\(1+c_j=1+d_j\). If \(\alpha=\beta\ne0\), use the second identity instead
to get \(1+d=s(1+c)\). The first forces \(\alpha'=\beta'\), and the second
gives \(\beta's^2=\beta\). For each \(i\), choose \(j\ne i\) with
\(1+c_j\ne0\). Cancelling the same factors in the third identity gives
\(c_i=d_i\). Once \(c=d\), the first two identities recover both
coefficients by choosing nonzero factors. The theorem
matching_differences_determine_spectrum checks these swap and fiber
calculations. [ContactFiber.lean](ContactFiber.lean)

## Increasing the contact count inside the finite parameter space

Fix the unitary and its real signed weights \(w_\sigma\). Suppose an input
\(p\) has a strict violation and exactly \(m\le5\) maximizing permutations,
with set \(S\). Choose \(\rho\in S\) and set
\(d_\sigma=z_\sigma-z_\rho\) and
\(L=\sum_\sigma w_\sigma z_\sigma-z_\rho\). Thus \(\Re L(p)>0\).
The nodes are distinct by the repeated-node result, and the functional
is nonzero. [Repeated.lean](Repeated.lean)

In \(\mathbb C^6\), fix the \(m-1\) complex polynomials
\(d_\sigma\) for \(\sigma\in S\setminus\{\rho\}\) and the complex polynomial
\(L\) at their values at \(p\). Choose any irreducible component of this
fiber containing \(p\). It has dimension at least \(6-m\ge1\) by Krull's
height theorem. If every other \(d_\sigma\) were constant on that component,
the singleton-fiber property would reduce it to \(\{p\}\). Thus some
remaining \(d_\sigma\) is nonconstant. Its image in the affine complex line
is dense and constructible, hence cofinite by Chevalley's theorem. In
particular its real part is positive somewhere on the same component.
[Dimension](https://stacks.math.columbia.edu/tag/00KD) · [Chevalley's theorem](https://stacks.math.columbia.edu/tag/054K)

The irreducible complex component is connected in the Euclidean topology.
The continuous function \(\max_{\sigma\notin S}\Re d_\sigma\) is negative at
\(p\) and positive at the point just obtained. It therefore vanishes at
some point of the component. The fixed old differences preserve all of
\(S\) as maximizers, and a new one is added. The excess stays equal to
\(\Re L(p)>0\). All parameters lie in the original affine space, so the
endpoint already has finite nodes and retains the original row order.
[Euclidean connectedness](https://www.math.uni-konstanz.de/~plaumann/CAG15/cagscript08.pdf#page=9)

At every new violating endpoint the nodes remain distinct by the
repeated-node result. Iterating while \(|S|\le5\) gives a strict violation
with at least six contacts. The algebraic-geometric movement argument
uses the checked complex fiber identity.

The same argument applies when there are more contacts but their evaluation
map on the complex block-function span has rank at most five. This span
contains every complex score array by expansion in row subsets, and it
contains the constants. The contact differences span the part of the
contact evaluation space annihilating the constant array, so their
dimension is one less than the evaluation rank \(r\). Fix a basis
of these differences and fix \(L\), for a total of \(r\) complex equations.
The movement still adds a contact whenever \(r\le5\). Iteration therefore
reduces the support test to contact evaluation rank at least six.
