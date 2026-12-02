# Support with eleven or more maximizing permutations

For every four-dimensional unitary and every complex matrix of rank at
most two, the signed mean of the real permutation products lies below
their maximum whenever at least eleven permutations attain that
maximum. A real direction in the determinant plane is absorbed into a
row scaling. The assertion also applies to every lifted H2 direction.

Write \(h_\sigma=\Re\prod_i A_{i,\sigma(i)}\),
\(M=\max_\sigma h_\sigma\), and \(g_\sigma=M-h_\sigma\).
The array \(g\) is a nonnegative block function. If its signed mean is
negative, its expansion into the 82 nonnegative extreme rays contains
an exceptional ray with positive coefficient and negative mean.
The singleton and pair rays have nonnegative means. Wherever \(g\)
vanishes, every ray with positive coefficient vanishes. Thus all
maximizers belong to the thirteen zeros of the selected exceptional
ray. Relabel the matrix and permutation scores to the canonical ray
\(e\) and denote these zeros by \(S\). [Block cone](BlockCone.py)

The signed replacement is supported at the identity with weight
\(-\tau<0\) and at \(s\in S\) with weights \(r_s\ge0\). Since the
positive coefficient of \(e\) gives \(g_{1234}>0\), scale the gap
to \(g_{1234}=2\). The contact coordinates \(z_s=g_s\) then give
\[
g=e+\sum_{s\in S}z_sR_s,\qquad z_s\ge0,\qquad
\sum_{s\in S}r_s z_s<2\tau.
\]
Here \(R_s\) varies a single contact coordinate in the block span.
At least eleven elements of \(S\) are maximizers, so at most two
coordinates \(z_s\) are positive.
[Signed replacement and coordinates](IsoclinicGlobal.md)

## The spectral equation on every gap

Use the degree-nine polynomial \(Q\) of the classical certificate.
On \(K(g)\ne0\) it satisfies
\[
Q(g)^2=-K(g)^2\det H\!\left(\frac{C(g)}{3K(g)}\mathbf1-g\right).
\]
The real spectral scores satisfy the cubic and have singular Hessian.
For a spectral gap and \(K(g)\ne0\), the vector inside the Hessian is
exactly the real score array. Thus \(Q(g)=0\) in that case.
[Construction of \(Q\)](IsoclinicGlobalClassical.md)

This equation extends to \(K(g)=0\). The constant Hessian annihilates
the constant vector, so \(K(g)=K(h)\). In permutation coordinates
this is the alternating sum of the squares of \(h\). Expanding the
real parts gives \(K(h)=\det(|A_{ij}|^2)/2\), since the entrywise square
of a rank-two matrix has rank at most three and its determinant is
zero. This is a real polynomial in the real and imaginary parts of
the rank-two factors. It is nonzero, as checked for the lifted chart
with \(c=(0,1,i,2),\alpha=1,\beta=i\), where \(K=4\).
The nonvanishing set is dense in the factor parameter space.
Continuity of the maximum and of \(Q\) proves \(Q(g)=0\) throughout.
Homogeneity preserves this equation after the gap normalization.

## Positivity on the two axes

The twelve simultaneous row and column symmetries of \(e\) partition
the 78 pairs into ten orbits. For \(g=e+xR_s+yR_t\), use
\(u=2-x-y\), \(v=2-x+y\), \(w=2+x-y\), \(a=2-x\), and \(b=2+x\).
The restrictions are as follows.

| Representative \((s,t)\) | \(128Q(g)\) |
| --- | --- |
| \(2143,3412\) | \(vwu^5(u^2-4xy)\) |
| \(2143,1423\) | \(v^3wu^5\) |
| \(2143,3142\) | \(a^6b(a+2y)^2\) |
| \(2143,4312\) | \(a^5(a+2y)[a^2b+y(6x^2+8)]\) |
| \(2143,2341\) | \(a^6b(a+2y)^2\) |
| \(1423,3241\) | \(v^3w^3u^3\) |
| \(1423,3142\) | \(a^6b(b+2y)^2\) |
| \(1423,2413\) | \(a^4b^3(a+2y)^2\) |
| \(3142,2413\) | \(512(1+x)^2(1+y)^2\) |
| \(3142,4312\) | \(512(1+x)^2(1+y)^2\) |

The exact checker reuses the classical evaluation of \(Q\). The grid
\((x,y)=(i,j)/150\) with \(i+j\le9\) stays in the positive reference
component. These 55 points determine each restriction of degree at
most nine by the triangular Newton interpolation basis.
[Exact checker](HoldenAxes.py)

On a double-transposition axis, \(r_s=\tau+C_i\) with \(C_i\) a
principal pair mass. A selected three-cycle has \(r_s=\tau+B_{jj}\),
and a four-cycle has a nonnegative pair mass. The strict budget
therefore gives \(u>0\) when both axes are in the first two groups,
and \(a>0\) when just the first axis is. In the two-double case, the
principal product bound \(C_i C_j\ge\tau^2\) and the strict budget give
\[
x+y+2\sqrt{xy}
\ \le\ x+y+(C_i x+C_j y)/\tau <2.
\]
Conjugating by the transposition of labels \(2,3\) exchanges the
two sign conventions for the exceptional ray and permutes the
principal blocks. These inequalities make every displayed polynomial
strictly positive under the strict budget, including one-axis
points and \(e\). This contradicts the spectral equation.
[Principal product bound](SpectralOrbit.md)

## A zero on the closed budget

The two unit quaternions \((-2,-2,-2,-1)/\sqrt{13}\) and
\((-1,-1,-1,-2)/\sqrt7\) give the rotation
\[
U=\frac1{\sqrt{91}}
\begin{pmatrix}8&-3&3&3\\-3&0&-1&9\\3&9&0&1\\-3&1&9&0\end{pmatrix}.
\]
Its replacement weights in the standard contact order, multiplied
by \(91^2\), are
\[
(-4;\ 85,85,85,\ 5828,4,4,4,\ 1,729,1,729,1,729).
\]
The \(3241\) endpoint of the closed budget is \(g=e+2R_{3241}\).
It has \(K=C=Q=0\), so the degree-nine Bernstein coefficient at that
vertex vanishes even though all thirteen weights are strictly
positive. Its gap is \(g_\sigma=2\mathbf1_{\sigma(2)=2}\).
The repeated spectrum \(c=(-1,1,-1,-1),\alpha=1,\beta=0\)
realizes it. The weighted gap is zero and support holds with
equality.

~~~sh
python -E -s -B -OO HoldenAxes.py
~~~
