# A product bound for the Holden obstruction

Write $B_{ia}$ for the singleton mass and $C_{ij,ab}$ for the mass of the event
$\sigma\{i,j\}=\{a,b\}$, with one-based row and column labels. Set

\[
t=\sum_i B_{ii},\qquad
\chi=C_{12,13}+C_{12,24}-C_{13,12}-C_{13,34},\qquad
\tau=(\chi-t)/4.
\]

For Holden's exceptional function $e=(\#\mathrm{fix}-\chi(\sigma))/2$ at the
identity and with the minus sign, $\mathbb E_w e=-2\tau$. Here $\chi(\sigma)$
applies the four block indicators in the formula for $\chi$ to a permutation.
For any four-dimensional unitary and any two distinct $i,j\in\{2,3,4\}$,

\[
\tau\le\sqrt{C_{1i,1i}\,C_{1j,1j}}.
\]

The exceptional functional and the real quaternion formulas use Holden's
notation. The Lean code verifies the sign convention for the quaternion map
$y\mapsto qy\overline r$ directly. [Holden's report](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-mi05-2026-09-13/report.tex) · [Lean matrix proof](SpectralOrbit.lean)

For real orthogonal matrices, take unit quaternions $q,r$ and put
$p_k=q_k^2$, $s_k=r_k^2$, where quaternion coordinates are zero-based.
Quaternionic conjugation in the spin representation only changes column
signs, so it preserves all squared minors. The diagonal and crossed minor
identities give

\[
\tau\le \Phi=2\!\left(\sqrt{\prod_k p_k}+\sqrt{\prod_k s_k}\right)
             -\sum_k p_k s_k.
\]

For the two blocks $13,13$ and $14,14$, take
$X=p_0-s_1$, $Y=p_1-s_0$, $Z=p_2-s_3$, and $W=p_3-s_2$.
These four differences sum to zero. The product of the two principal minors,
up to sign, is $(X+Z)(X+W)=ZW-XY$. If
$d=\sqrt{p_0p_1}-\sqrt{p_2p_3}$ and
$e'=\sqrt{s_0s_1}-\sqrt{s_2s_3}$, then

\[
\Phi=XY+ZW-d^2-(e')^2.
\]

If $XY$ or $ZW$ is nonpositive, this is at most $|ZW-XY|$.
Otherwise the two pairs of differences have opposite signs. Put
$a=\sqrt{p_0p_1}-\sqrt{s_0s_1}$ and
$b=\sqrt{p_2p_3}-\sqrt{s_2s_3}$. Then $a,b$ have opposite signs,
$a^2\ge XY$, and $b^2\ge ZW$. The last two inequalities are squares,
for example $a^2-XY=(\sqrt{p_0s_0}-\sqrt{p_1s_1})^2$. Therefore

\[
d^2+(e')^2\ge\tfrac12(d-e')^2
 =\tfrac12(|a|+|b|)^2\ge 2\min(XY,ZW),
\]

which again gives $\Phi\le|ZW-XY|$. Jointly permuting the three nonzero
quaternion coordinate labels proves the other pairs. [Scalar proof](SpectralOrbitScalar.lean)

Every complex unitary has block masses equal to a convex combination of two
real orthogonal block laws. The quantity $\tau$ is linear in the block law.
Cauchy–Schwarz bounds the convex combination of the two real geometric means
by the geometric mean of the mixed masses. This proves the displayed
inequality for complex unitaries. [Two real block laws](RealSupport.lean)

In particular, a permutation gap of the form
$g=\mu e+\nu\mathbf 1_{\sigma\{1,3\}=\{1,3\}}+
\xi\mathbf 1_{\sigma\{1,4\}=\{1,4\}}$ has nonnegative signed mean whenever
$\mu,\nu,\xi\ge0$ and $\mu^2\le\nu\xi$. Indeed,
$\nu C_{13,13}+\xi C_{14,14}\ge2\mu\sqrt{C_{13,13}C_{14,14}}\ge2\mu\tau$.
[Support corollary](SpectralOrbit.lean)
