# The eleven-contact support theorem

For every four-dimensional unitary, every complex spectrum and every real
linear functional, the canonical H2 support inequality holds if the
following eleven permutations attain the maximum. Additional maximizers
are allowed. Permutations are written in one-line notation.

\[
1342,2143,2341,2413,2431,3124,3142,3421,4123,4213,4312.
\]

Write \(g\) for the gap between the maximum and the score at a permutation.
Let \(e\) be Holden's exceptional function at the identity with the minus
sign. Let \(A\) and \(B\) indicate the principal pair assignments on
\(\{1,3\}\) and \(\{1,4\}\), respectively. The eleven contacts, together with
the gaps at `1243`, `3412` and `4321`, give fourteen independent
coordinates. Integer interpolation gives \(g=\mu e+\nu A+\xi B\), with
\(\mu,\nu,\xi\) equal to the latter three gaps. The interpolation follows
from identities between the complex permutation products and remains
valid after taking real parts and subtracting from a common height.
[Interpolation and support](SpectralContact.lean)

The real spectral scores satisfy two equations. Take the fourteen
independent permutation products \(z\) in `basisIndex`, let \(F\) be
the skew cubic of Howard, Millson, Snowden and Vakil, and set
\(H=\operatorname{Hess} F\). Lean verifies \(H(z)z=0\) directly on
\(z_\sigma=c_{\sigma(0)}(1+c_{\sigma(1)})(\alpha+\beta c_{\sigma(2)})\).
For \(z=x+iy\) this gives \(H(x)x=H(y)y\) and \(H(x)y=0\). Symmetry of
the cubic tensor implies \(6F(x)=x^\mathsf{T}H(x)x=0\). If \(y\ne0\),
the Hessian has \(y\) in its kernel. For \(y=0\), either \(x\) is a
nonzero kernel vector or the Hessian vanishes. The same two equations
hold for every real rescaling of the scores. [Lean equations](SpectralMatching.lean) · [Source of the cubic](https://doi.org/10.1112/plms/pds016)

For \(\mu>0\), put \(a=\nu/\mu,\ b=\xi/\mu\) and \(t=-M/\mu\), where
\(M\) is the maximum. On the normalized negative scores
\(x=t\mathbf1+e+aA+bB\), the equations reduce to

\[
F(x)=1+t(1+ab),\qquad
\det H(x)\big|_{t=-1/(1+ab)}
=-\frac{4(1+a)^2(1+b)^2(ab-1)^2}{(1+ab)^2}.
\]

Thus \(\nu\xi=\mu^2\). The Lean proof establishes the needed kernel
implication by fraction-free elimination under \(ab\ne1\). After twelve
pivots the last two-by-two minor is
\(-(1+b)(1+a)^2(ab-1)(ab+1)^2\). Each eliminated equation is checked
by a polynomial identity. Setting the fourth coefficient to zero in the
ten-contact certificate independently verifies the displayed determinant.
[Kernel certificate](SpectralFace.lean) · [Exact determinant verifier](SpectralOrbitTen.py)

Let \(\tau=-\mathbb E_w e/2\). The unitary bound
\(\tau\le\sqrt{\mathbb E_w A\,\mathbb E_w B}\) and the coefficient identity
give \(\mathbb E_w g\ge0\) by the arithmetic-geometric mean inequality.
At \(\mu=0\), the two nonnegative block masses give the bound directly.
The theorem `eleven_contact_support` uses the original lifted vertices
and an arbitrary real-linear functional. Row and column relabeling
transports this case to other labellings. [Unitary bound](SpectralOrbit.lean) · [Final Lean theorem](SpectralContact.lean)
