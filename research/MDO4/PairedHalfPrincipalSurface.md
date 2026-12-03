# The equal-half principal surface of section 2

In six-axis section 2 with support `(0,1,2,3,4,9)`, fix the three
principal coefficients at $1/2$. Every choice of the remaining
coefficients $d,e,f\ge0$ is excluded by the complex rank-two matching
equations. The proof uses a fixed Hessian splitting and a sign test on
the two-variable positive-root graph. [Exact checker](PairedHalfPrincipalSurface.py)

Write $g$ for the fourteen gap coordinates and $J=H(\boldsymbol 1)$.
Set $K=g^{\mathsf T}Jg/2=7/4+f/2>0$ and
$N=g^{\mathsf T}H(g)g/6=9/8+d+e+de+f$. If a complex rank-at-most-two
matrix realizes the gaps, its matching coordinates have real part
$h=M\boldsymbol 1-g$ and imaginary part $y$. The matching equations
give $H(h)y=0$ and $H(y)y=H(h)h$. They imply $h^{\mathsf T}H(h)h=0$
by symmetry of the polarized cubic, so $M=N/K$. The same symmetry
and $J\boldsymbol 1=0$ give $y^{\mathsf T}Jy=h^{\mathsf T}Jh=2K>0$.
These conditions also apply after rescaling any positive exceptional
coefficient to one by scaling a row of the realizing matrix.
[Matching equations](SpectralCubic.md)

## Two invariant subspaces

On permutation coordinates the map $\sigma\mapsto (34)\sigma^{-1}(34)$
induces an involution on the fourteen-dimensional space. The checker
recovers its ten-dimensional and four-dimensional eigenspaces and
checks their orthogonality for $J$ and $H(g)$. In the resulting
four-dimensional basis the restriction of $J$ is
$-2vv^{\mathsf T}$, where $v=(0,1,-1,-1)$.

Set $S=d+e$, $P=de$, and $E=4P+4S+3$. Equivalently
$S=2s$, $P=s^2-z/4$ for $s=(d+e)/2$ and $z=(d-e)^2$. Define

\[
\begin{aligned}
A&=12P+8S-51,\\
B&=16P^2+24PS+8S^2-80P-94S-87,\\
C_0&=32P^2+84PS+52S^2+68P+87S+36,\\
q&=Af^2+Bf-C_0.
\end{aligned}
\]

Let $D_+(m)$ and $D_-(m)$ be the determinants of the restrictions of
$mJ-H(g)$ to the two eigenspaces. The checker verifies

\[
D_+(M)=\frac{E^2q}{4K},\qquad
D_-(M)=-\frac{q}{K},\qquad
D_+'(M)=E\,(Uf^2+Vf+W),
\]

where

\[
\begin{aligned}
U&=12P+8S-2,\\
V&=32P^2+48PS+16S^2-68P-90S-135,\\
W&=-64P^2-168PS-104S^2-184P-225S-117 .
\end{aligned}
\]

Thus singularity of $H(h)$ forces $q=0$. The checker also identifies
the original section factor with $-Eq/64$.

## Sign on the whole positive-root graph

When $A\le0$, we have $0\le S\le51/8$ and
$0\le P\le(51-8S)/12$. As a function of $P$, $B$ is convex and
negative at both endpoints. At $P=0$ it is $8S^2-94S-87<0$. At the
other endpoint it is $-2(4S^2+132S+621)/9$. Since $C_0>0$,
this leaves $q<0$ for $f\ge0$. For $A>0$ there is exactly one
positive root,

\[
f=\frac{-B+\sqrt{B^2+4AC_0}}{2A}.
\]

The base $\{(d,e)\in[0,\infty)^2\mid A>0\}$ is path connected. The
coefficient $A$ increases in both variables, so two points can be
joined through their coordinatewise maximum. The root function is
continuous on that base.

The negative Sylvester determinant of $q$ and $Uf^2+Vf+W$, viewed as
quadratics in $f$, is

\[
R=(AV-BU)(BW+C_0V)-(AW+C_0U)^2.
\]

It is strictly positive whenever $S,P\ge0$ and $A>0$.
For $S\ge51/8$, substitute $S=51/8+t$ and $P=u$.
For $S<51/8$, substitute $S=51t/(8(1+t))$ and
$P=51/(12(1+t))+u$. In both charts $t,u\ge0$.
After clearing the positive denominator, both coefficient lists are
nonnegative with positive constant term. Consequently $D_+'(M)\ne0$
on the entire root graph.

The ten-dimensional block therefore has a one-dimensional kernel.
The derivative of its determinant in the $J$ direction is a
nonzero multiple of the value of $J$ on a kernel generator, by the
rank-one adjugate formula. That value has constant sign on the root
graph, since a kernel generator can be chosen continuously in a
neighborhood of each point. The checker finds the sign negative at
$(d,e,f)=(4,4,19/5)$. The four-dimensional block is already
nonpositive for $J$. Thus $y^{\mathsf T}Jy\le0$ for every
$y\in\ker H(h)$, which contradicts $y^{\mathsf T}Jy=2K>0$.

```sh
python -E -s -S -B -OO research/MDO4/PairedHalfPrincipalSurface.py
```
