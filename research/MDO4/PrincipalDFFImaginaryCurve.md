# An imaginary-part obstruction on the row 4 curve

Fix the four ordinary coefficients \((a,b,d,e)=(1/6,1/4,128,8)\) in section 4, in the stored axis order \((0,1,2,3,7,8)\). For every \(f>0\), its signed section polynomial has exactly one root \(0<c<1\). At this root the real score has positive quadratic value for \(J=H(\mathbf1)\), and \(J\) is negative definite on the two-dimensional kernel of the score Hessian. Hence no rank-at-most-two complex matching realizes this score. The isolated example at \(f=1/8\) belongs to this curve. [Exact curve certificate](PrincipalDFFImaginaryCurve.py) · [Isolated example](PairedProjectionObstructions.md) · [Lean exclusion from the Gram signs](CommonImaginaryQuadrics.lean)

## Root and normalization

After specialization the signed section is a positive multiple of \((1+f)(fD-N)\), where

\[
N=8487583331c-2033151925-109999888c^2,\qquad
D=502666429c^2-8487583331c+2033151925.
\]

On \([0,1]\), \(D\) is strictly decreasing and \(N\) strictly increasing. The polynomial \(fD-N\) changes from positive to negative. At its root, \((1+f)D=392666541c^2>0\), so both \(D,N\) are positive. The endpoint signs place \(c\) in \((6/25,4861/20000)\).

Multiply the gap by \(12D\) to form \(g\). Set \(k=g^{\mathsf T}Jg\), \(T=g^{\mathsf T}H(g)g\), and \(S=26441-23383c+1457c^2\). The fourteen entries of \(h=(T\mathbf1-3kg)/(36SD)\) are integer polynomials of degree at most four. The checker proves \(k=12(14840525-60978238c)SD>0\) and \((36SD)^2 h^{\mathsf T}Jh=9k^3\). Thus \(h\) is a nonzero real multiple of the required real score and \(h^{\mathsf T}Jh>0\).

## Kernel sign

Take the leading \(12\times12\) block of \(H(h)\), with determinant \(\delta\). Solving its first twelve equations by Cramer's rule gives polynomial vectors \(u,v\) with last coordinates \((\delta,0),(0,\delta)\). The checker verifies all fourteen equations for both vectors. The determinant, the first Gram entry \(u^{\mathsf T}Ju\), and the two-by-two Gram determinant have respective signs \(+, -, +\) throughout the allowed interval with \(D>0\). Therefore \(u,v\) span the kernel there, and the restriction of \(J\) is negative definite.

Each Cramer coordinate has degree at most 48. The kernel equations have degree at most 52 and the Gram determinant at most 192. Evaluations at 193 distinct integers establish the stated polynomial identities. After removing the displayed factors in the checker, the remaining three factors have degrees zero, five and four. Their coefficients after the interval substitution certify their signs on the full interval. A matching lift would give an imaginary vector \(y\) with \(H(h)y=0\) and \(y^{\mathsf T}Jy=h^{\mathsf T}Jh>0\), which is impossible. The curve identities and signs are checked by exact Python arithmetic. Lean checks the implication from the two Gram signs to the matching exclusion. [Matching quadrics](SpectralCubic.lean) · [Fixed-form implication](CommonImaginaryQuadrics.lean) · [Mixed-coefficient version](KernelPencilSign.lean)

From the repository root run

```sh
python -E -s -S -B -OO research/MDO4/PrincipalDFFImaginaryCurve.py
```
