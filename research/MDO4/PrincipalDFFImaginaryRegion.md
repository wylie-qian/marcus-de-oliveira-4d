# Three varying parameters on the section 4 root graph

Fix only the principal coefficients \(a=1/6,b=1/4\) in section 4, in the stored axis order \((0,1,2,3,7,8)\). For every

\[
d>4,\qquad (d-4)(e-3)\ge15,\qquad f>0,
\]

the section has exactly one root \(0<c<1\). No complex rank-at-most-two matching realizes its gap. The region includes every \(d,e\ge8\) and \(f>0\). At \(d=128\) a separate calculation covers the additional values of \(e\) below the displayed boundary. [Three-parameter checker](PrincipalDFFImaginaryRegion.py) · [Full slice at d=128](PrincipalDFFImaginarySurface.md)

Let \(D_0,N\in\mathbb Z[c,d,e]\) be the two coefficients obtained by removing \(1+f\) and the integer content of the stored section. The remaining equation is \(P=fD_0-N=0\). It is quadratic in \(c\). Set \(d=4+s\), \(e=3+15/s+t\) with \(s>0,t\ge0\). After clearing powers of \(s\), \(P(0)>0>P(1)\) follows from coefficient signs, including \(t=0\). Opposite endpoint signs give a unique simple root in the open interval. It varies continuously because each subsequential limit in \([0,1]\) has to be that root. Its graph over the connected parameter region is connected.

Multiply the fourteen gap coordinates by \(12D_0\), write \(g\) for this vector, and put \(J=H(\boldsymbol1)\), \(K=g^\mathsf{T}Jg\), and \(C_0=g^\mathsf{T}H(g)g\). Divide \(C_0\boldsymbol1-3Kg\) by its common polynomial factor \(S\) to obtain \(x\). The checker verifies \(S^2x^\mathsf{T}Jx=9K^3\). It builds two polynomial columns \(u,v\) from rationally normalized Cramer columns at the eleven integers \(d=7,\ldots,17\) and checks all 28 entries of \(H(x)u=H(x)v=0\) as identities in \(c,d,e\). The interpolation nodes serve to construct the columns. The full polynomial identities establish their validity.

Let \(G=\det([u,v]^\mathsf{T}J[u,v])\). Together \(D_0,K,S,G\) have five distinct nonconstant factors. For each factor \(r\) the checker computes \(\operatorname{Res}_c(P,r)\), factors it exactly, and checks strict coefficient signs on the same chart. These quantities are nonzero on the root graph. At \(d=128,e=8,c=241/1000\), direct rational evaluation gives \(f=N/D_0>0\), \(K>0\), \(u^\mathsf{T}Ju<0\), and \(G>0\). Connectedness propagates the signs of \(K\) and \(G\). A symmetric two-dimensional Gram matrix with positive determinant cannot acquire a zero diagonal entry, so it remains negative definite.

At a root, \(D_0\ne0\) makes the original section root simple in \(f\). The checked signed-square identity for section 4 and the simple-root rank bound therefore give Hessian nullity at most two. The nonzero Gram determinant makes \(u,v\) independent, so they span the kernel. Its negative quadratic form excludes the imaginary part required by a complex matching with real coordinates \(x\), since \(x^\mathsf{T}Jx>0\). The integral section square, the general nullity bound and the matching implication are Lean results. The specialized polynomial identities and sign calculations above use exact arithmetic in python-flint 0.9.0. [Section square](SixKroneckerValue.lean) · [Simple-root rank and span](SimpleRootKernelPlane.lean) · [Matching exclusion](CommonImaginaryQuadrics.lean)

Run from the repository root.

```sh
python -m pip install python-flint==0.9.0
python -B -OO research/MDO4/PrincipalDFFImaginaryRegion.py
```
