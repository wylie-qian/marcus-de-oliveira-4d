# Variance of a real assignment cost

Let \(t_{ia}\in\mathbb R\), \(X_\sigma=\sum_i t_{i,\sigma(i)}\), and let \(w_\sigma\) be the signed determinant weights of a unitary matrix \(U\). Set \(V=(t\circ U)U^*\), where the product inside the parentheses is entrywise. Then

\[
2\left(\sum_\sigma w_\sigma X_\sigma^2-
            \left(\sum_\sigma w_\sigma X_\sigma\right)^2\right)
 =\sum_{i,j}\lvert V_{ij}-\overline{V_{ji}}\rvert^2.
\]

The first marginal gives the mean \(V_{ii}\) of row \(i\). For different rows \(i,j\), summing the ordered two-row minor identity gives the joint second moment \(V_{ii}V_{jj}-\Re(V_{ij}V_{ji})\). Unitarity gives \(\sum_j |V_{ij}|^2=\sum_a t_{ia}^2|U_{ia}|^2\). Summing the diagonal and off-diagonal contributions yields the displayed identity for every finite matrix size. Its right side gives a necessary positive-semidefinite covariance condition for the four-dimensional weights. [Unitary identity and variance inequality](AssignmentVariance.lean) · [Ordered pair marginals](PairMarginal.lean)

For the weights in PR #44345, take \(X_\sigma=\mathbf 1_{\sigma(2)=4}+\mathbf 1_{\sigma(3)=3}\) in one-based notation. The two single-indicator expectations vanish and the joint assignment has mass \(-1/3\). Thus \(\mathbb E X=0\) and \(\mathbb E X^2=-2/3\). [Original relaxed example](Certificate.lean) · [Exact evaluation](AssignmentVarianceWitness.py)

The second relaxed law has nonnegative variance for **every** real assignment cost. Write its integer weights as \(N_\sigma\) with sum \(D=10000\). For the 16 assignment indicators \(I_p\), the integer covariance matrix has entries \(D\sum N_\sigma I_p I_q-(\sum N_\sigma I_p)(\sum N_\sigma I_q)\). Rational elimination gives nine positive squares. Lean checks all 256 entries of their common-denominator Gram factorization and proves the assignment variance inequality for arbitrary \(t\). The same fixed law satisfies all 70 block and 24 atom-square conditions and violates a relative supporting facet for every row order. Its failure of the two-row phase bound excludes a unitary realization. [Gram certificate and universal Lean bound](AssignmentVarianceWitness.lean) · [Exact reconstruction](AssignmentVarianceWitness.py) · [All row orders](RelaxedOrders.lean) · [Unitary exclusion](RelaxedWitness.lean)

```sh
python -E -s -B -OO research/MDO4/AssignmentVarianceWitness.py
```
