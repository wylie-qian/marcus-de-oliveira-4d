# Ten contacts from the eleven-contact face

Let $e$ be Holden's exceptional function at the identity with the minus sign,
and let $A,B$ be the principal block indicators for $13,13$ and $14,14$.
Write $Z$ for the common zero set of $e,A,B$.
For every $u\in Z$, every real spectral support gap that vanishes on
$Z\setminus\{u\}$ has nonnegative signed mean for all four-dimensional
unitaries. The result treats eleven specified sets of ten contacts.
[Principal block product bound](SpectralOrbit.md)

The 82-ray enumeration of the nonnegative block functions gives exactly
$e,A,B,T$ as the rays vanishing on the specified ten contacts. The fourth
ray $T$ depends on the omitted permutation as follows. Pair labels are
one-based. [Block cone enumeration](BlockCone.py)

| Omitted permutation | Block indicator $T$ | Case |
| --- | --- | --- |
| `1342`, `2431`, `3124`, `4213` | $B_{11}$, $B_{33}$, $B_{44}$, $B_{22}$ respectively | Singleton |
| `2143` | $C_{12,12}$ | Third principal block |
| `2341`, `4123` | $C_{12,23}$, $C_{12,14}$ respectively | First crossed block |
| `2413`, `3142` | $C_{13,12}$, $C_{13,34}$ respectively | First crossed block with $a,b$ interchanged |
| `3421`, `4312` | $C_{14,13}$, $C_{14,24}$ respectively | Other crossed block |

A spectral gap belongs to the block span by expansion of the products of
nodes in the lift. It is nonnegative pointwise, so in this contact face it
is $\mu e+\nu A+\xi B+\delta T$ with nonnegative coefficients. If $\mu=0$,
the mean is nonnegative by the block identities. Otherwise divide by
$\mu$ and write the normalized gap as $e+aA+bB+dT$.

Let $F$ be the skew cubic of Howard, Millson, Snowden and Vakil in the
fourteen bipartite matching coordinates, and let $H$ be its Hessian. The verifier expands the fourteen
quadratic equations $H(z)z=0$ on the complex spectral scores $z$. For
$x=\Re z$, $y=\Im z$ they give $H(x)x=H(y)y$ and $H(x)y=0$, using the
symmetry $H(x)y=H(y)x$. Thus $6F(x)=x^{\mathsf T}H(x)x=0$ and $H(x)$
has a kernel. If $y=0$, the vector $x$ is in the kernel, and if $x=0$
the Hessian is zero. These conditions are homogeneous, so apply them to
$t\mathbf1+e+aA+bB+dT$ where $t$ is minus the support height divided by
$\mu$.

In the following table, $F=tQ+P$ and
$\det H\big|_{t=-P/Q}=-4S^2K^2/Q^2$. The computation checks each of the
eleven cases separately. [Exact verifier](SpectralOrbitTen.py)

| Case | $Q$ | $P$ | $S$ | $K$ |
| --- | --- | --- | --- | --- |
| Singleton | $1+ab$ | $1+d$ | $(1+a)(1+b)(1+d)^2$ | $ab-d-1$ |
| Third principal block | $1+ab+ad+bd$ | $1+abd$ | $(1+a)(1+b)(1+d)$ | $2abd-ab-ad-bd+1$ |
| First crossed block | $1+ab-ad+d$ | $1+d$ | $(1+b)(1+d)$ | $(a+d+1)(ab-1)-a(a+1)d$ |
| Other crossed block | $1+ab+d$ | $1+d$ | $(1+a)(1+b)(1+d)^2$ | $ab-1$ |

Since $P>0$, the cubic equation forces $Q\ne0$. Since $S>0$, the singular
Hessian forces $K=0$. For the singleton and both crossed-block cases this
gives $ab\ge1$, and the two principal block bounds give
$a\mathbb E A+b\mathbb E B\ge2\tau$, where $\mathbb E e=-2\tau$.
For the third principal block case, let $a$ denote the largest of the
three coefficients, using symmetry. It is at least $1/2$ since
$ab+ad+bd-2abd=1$. Hence $a(b+d)=1+(2a-1)bd\ge1$. If $\tau>0$, let
$P_A,P_B,P_T$ be the masses of the three principal blocks in this order.
The pair bounds give $P_B,P_T\ge\tau^2/P_A$, with $P_A>0$. Therefore

\[
aP_A+bP_B+dP_T\ge aP_A+(b+d)\tau^2/P_A\ge2\tau.
\]

For $\tau\le0$, all four contributions to the signed mean are
nonnegative. This proves the support bound in every listed case.

## Reproducing the certificate

Run `python -E -s -B -OO SpectralOrbitTen.py` from this directory.
The cubic identity has individual degrees at most three and is checked
on four distinct values of each parameter. For the determinants,
$D(t,a,b,d)=\det H(t\mathbf1+e+aA+bB+dT)$ has individual degrees at most
four. The verifier checks that the coefficient matrix of each of the
four parameters has rank four. Multilinearity in the determinant columns
makes every higher coefficient vanish. Since $P,Q$ are multiaffine,
$Q^4D(-P/Q,a,b,d)$ has individual degrees at most eight. The displayed
formula makes this polynomial $-4Q^2S^2K^2$, also of individual degrees at
most eight. At every point of a nine-by-nine-by-nine integer grid the
denominator $Q$ is positive. Integer Bareiss elimination verifies the
identity there after multiplying both sides by $Q^{10}$. Polynomial
interpolation proves the identity on the entire parameter space.
