# Principal-slack certificates on four axes

`PrincipalSectionPositivity.evaluate_pos` establishes strict positivity of
eight four-axis matching factors under the original strict unitary budget.
Their row numbers in `FourSectionData` are \(2,3,4,5,7,8,9,11\). Each row begins
with the two distinct principal axes \(0,1\).

Write \(m_i\) for the ordinary mass on active axis \(i\) and
\(2\tau=-E_U(e)\) for the negative exceptional expectation. The strict
budget is \(\sum_i x_i m_i<2\tau\). All \(x_i,m_i\) are nonnegative, so
\(\tau>0\). For a distinguished principal axis \(\star\), let
\(A=m_\star\) and let \(J\) consist of the other principal axes used in the
substitution. The unitary pair bound supplies \(\tau^2\le A m_i\) for
each \(i\in J\). When \(J\) is nonempty this gives \(A>0\). Dropping the
remaining costs and multiplying by \(A\) gives

\[
x_\star A^2 + \tau^2 \sum_{i\in J} x_i < 2\tau A.
\]

If \(x_\star>0\) and \(x_\star\sum_{i\in J}x_i\ge1\), this inequality
implies \((x_\star A-\tau)^2<0\). Thus the slack
\(u=1-x_\star\sum_{i\in J}x_i\) is strictly positive, including when the
distinguished coordinate vanishes or \(J\) is empty. The Lean theorem
`unitary_slack_pos` allows any finite section with distinct axes.

For a term \(c x^\alpha\), put \(n(\alpha)=\sum_{i\in J}\alpha_i\)
and expand

\[
c x^\alpha\left(u+x_\star\sum_{i\in J}x_i\right)^{D-n(\alpha)}.
\]

The base equals one on the strict budget, so summing the expanded and
merged monomials preserves the value of the original factor. In the eight
four-axis rows, \(\star=0\), \(J=\{1\}\), and \(D=2\). The Lean kernel
checks directly on the supplied table that all coefficients of the
resulting polynomial are nonnegative and that a positive coefficient has
zero ordinary exponents. The anchor in all eight rows is \(u^2\) with
coefficient one. Its positivity gives the strict bound even if some
ordinary coordinates are zero.

The definitions `check` and `value_pos_of_check` apply the same exact
expansion and positivity argument to a general signed sparse table.
`evaluate_pos_of_check` combines them with the original unitary budget
and applies to five- and six-axis sections whenever the test succeeds.
[Lean proof and checker](PrincipalSectionPositivity.lean)
