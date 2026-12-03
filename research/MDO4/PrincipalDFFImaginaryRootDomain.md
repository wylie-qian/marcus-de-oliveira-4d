# The full positive row 4 root domain with two fixed principal coefficients

Fix \(a=1/6,\ b=1/4\) in the stored axis order \((0,1,2,3,7,8)\). For every \(d,e,f>0\), each section root with \(0<c<1\) is excluded by the matching quadrics. The kernel argument also applies at roots where the leading twelve-dimensional Cramer block is singular. [Exact polynomial checker](PrincipalDFFImaginaryRootDomain.py)

## The two-variable description

Remove \(1+f\) and the integer content from the section to write its root equation as \(fD_0=N\). Put

\[
\begin{aligned}
A&=576d^2-1680d-2135,&
B&=35(24d+23),\\
C_0&=1656d^2+3815d+2135,&
L&=1632d^2+2660d+1050,&
M&=1156d^2+2240d+1085,\\
z&=(d+e+1)(1/c-1),&
S&=z+d+1,& Y&=Ae.
\end{aligned}
\]

The checker verifies both identities

\[
D_0/c^2=Bz(z+d)+S(C_0-Y),\qquad
R=(N+D_0)/c^2=e(Y-L)+M .
\]

If \(D_0\le0\), the first equation forces \(Y>C_0>L\) and hence \(R>0\). This contradicts \(N=fD_0\), including the case \(N=D_0=0\). Thus \(D_0,N>0\). If \(Y\le L\), then \(R\le M\) while \(D_0/c^2\ge(d+1)(C_0-L)>M\), where the last difference is \((24d+23)d^2\). Hence \(Y>L>0\) and \(A>0\).

Conversely, choose \(d>(35+4\sqrt{210})/24\) and \(z>0\). Set \(U=SC_0+Bz(z+d)\) and \(X=U-SL-M>0\). Positive \(D_0\) is equivalent to \(Y<U/S\). The condition \(N>0\) is equivalent to

\[
A N/c^2=(Y-L)(Y+AS)-AX>0 .
\]

The quadratic on the right has negative constant and positive leading coefficient, so it has a unique positive root \(Y_-\). Its values at \(Y=L\) and \(Y=U/S\) have opposite signs. The exact admissible interval is \(Y_-<Y<U/S\), with \(e=Y/A\), \(c=(d+e+1)/(d+e+1+z)\) and \(f=N/D_0\). Thus the graph has just the positive-denominator component. Every point of the interval satisfies the simpler rational bounds

\[
L+\frac{ASX}{U+AS^2}<Y<\frac US .
\]

## The actual kernel plane

For the gap \(G=12g\), set \(k=G^\mathsf{T}JG/2\) and \(p=G^\mathsf{T}H(G)G/6\), with \(J=H(\boldsymbol1)\). The checker expands the determinant pencil and verifies

\[
k^2\det H((p/k)\boldsymbol 1-G)
=-\frac{12^{14}}4\big((1+f)(fD_0-N)\big)^2 .
\]

Here \(k>0\), and the section root in \(f\) is simple since \(D_0>0\). The polynomial Hessian obtained by clearing the \(k\) denominator has determinant vanishing to order two, so its nullity at the root is at most two. A constant change to a basis of the kernel at the root makes one column per kernel dimension divisible by the displacement parameter, which gives the order bound. [Lean root-order bound](SpectralRootOrder.lean) · [Lean height-kernel specialization](SimpleRootKernelPlane.lean)

The checker uses the normalized height score \(x\) and the polynomial kernel columns \(u,v\) constructed by the region checker. Their 28 kernel equations hold as polynomial identities. The common height factor is positive throughout the domain, so \(x\) is a nonzero multiple of the height score above and \(x^\mathsf{T}Jx>0\). [Construction of the columns](PrincipalDFFImaginaryRegion.py)

Let \(r\) be the polynomial common divisor of the entries of \(u\wedge v\), and let \(\omega=(u\wedge v)/r\), represented by its skew matrix. The identities \(H(x)\omega=0\) and the quadratic Plücker identities hold after division because they are polynomial identities in an integral domain. The induced Gram form of \(J\) on \(\omega\) is the polynomial \(\det([u,v]^\mathsf{T}J[u,v])/r^2\). The checker writes it as \(-D_0\ell^5 G_0\), where \(\ell=-3K/S_0<0\) for the scaled gap quadratic \(K\) and the common height factor \(S_0\). The polynomial \(G_0\) has 228 terms.

To check \(G_0>0\), substitute \(e=Y/A\) and \(c=(d+e+1)/(d+e+1+z)\). Substitute a positive projective coordinate between the two rational bounds for \(Y\) and clear the positive denominators. Finally put \(d=(35+4\sqrt{210}+u_0)/24\) with \(u_0>0\). All resulting coefficients in \(\mathbb Q(\sqrt{210})\) are strictly positive. The checker reduces powers modulo \(s^2-210\) for \(s=\sqrt{210}\) and determines the sign of each \(a+bs\) by comparing integers, using \(a^2\) and \(210b^2\) when the signs differ.

In particular, \(\omega\) is nonzero at every root even if \(r=0\) there. Choose any \(i<j\) with \(\omega_{ij}\ne0\). Columns \(i,j\) of the skew matrix lie in the Hessian kernel, and their restriction to rows \(i,j\) has determinant \(\omega_{ij}^2\). The two columns therefore span the actual kernel. Their exterior product is \(\omega_{ij}\omega\) by the Plücker identities, so their \(J\)-Gram determinant is strictly positive. This argument also supplies a basis at every zero of the original Cramer pivot.

The fixed matrix \(J\) has rank four, a negative diagonal entry and a principal four-dimensional determinant equal to one. Its positive and negative indices are both two, since \(x^\mathsf{T}Jx>0\). The kernel is \(J\)-orthogonal to \(x\) by \(H(x)\boldsymbol1=Jx\). A positive definite kernel plane would give a positive three-dimensional subspace with \(x\), so its positive Gram determinant forces negative definiteness. The matching quadrics require an imaginary part in that kernel with \(J\)-value \(x^\mathsf{T}Jx>0\), which is impossible. [Matching quadrics](SpectralCubic.lean) · [Lean fixed-form implication](CommonImaginaryQuadrics.lean)

The specialized identities and signs are checked by exact arithmetic in python-flint 0.9.0. The linked Lean modules prove the general implications. Run from the repository root.

    python -m pip install python-flint==0.9.0
    python -B -OO research/MDO4/PrincipalDFFImaginaryRootDomain.py
