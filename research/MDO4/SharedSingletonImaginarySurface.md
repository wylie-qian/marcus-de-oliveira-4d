# The fixed-principal positive-root surface of section 5

Fix \((a,b,c)=(1/2,1/4,1/6)\) in the stored axis order \((0,1,2,3,7,9)\). For every \(e,f>0\), any positive root in \(d\) has a negative definite fixed matching form on the Hessian kernel. This includes the projection witness at \(e=1/64,\ f=32\). [Projection witnesses](PairedProjectionObstructions.md)

## Positive roots

Write \(Q(d,e,f)\) for 2304 times the specialized section and \(q_i(e,f)\) for its coefficient of \(d^i\). The checker verifies that \(q_0,q_1\) have positive coefficients and

\[
q_3=384(6ef-e-3f+13),\qquad
q_2=(1+e)(1+f)q_3+768ef+4432e+4176f+8924.
\]

When \(q_3\ge0\), every term \(q_i d^i\) is nonnegative and \(q_0>0\). When \(q_3<0\), the function \(Q/d^2\) is strictly decreasing from \(+\infty\) to \(-\infty\) on positive \(d\), with derivative \(q_3-q_1/d^2-2q_0/d^3\). Its unique positive root is simple. The inequality \(q_3<0\) holds in exactly two cases, namely \(e<1/2,\ f>(13-e)/(3-6e)\) and \(f<1/6,\ e>(13-3f)/(1-6f)\). The two charts cover these cases with \(s,r>0\), and both give \(q_3=-192r/(1+s)\).

| \(e\) | \(f\) | Lower bound for \(d/(1+s)\) | Upper bound for \(d/(1+s)\) |
| --- | --- | --- | --- |
| \(s/[2(1+s)]\) | \((26+25s+r)/6\) | \(4+(100+90s)/r\) | \(5+(150+110s)/r\) |
| \((26+25s+r)/2\) | \(s/[6(1+s)]\) | \(11+(250+250s)/r\) | \(13+(400+350s)/r\) |

Clearing positive denominators gives positive coefficients for \(Q\) at the lower bound and for \(-Q\) at the upper bound. The unique root lies strictly between the two endpoints. If their values for \(d\) are \(L\) and \(U\), the substitution \(d=(L+tU)/(1+t)\) covers the open interval for \(t>0\).

## Kernel signs

Let \(G=12g\) for the original gap vector and \(J=H(\boldsymbol 1)\). Put

\[
k=12ef+10e+6f+15,\qquad p=1728(d+ef+e+f)+1764,\qquad
x=(p\boldsymbol 1-12kG)/12.
\]

The checker verifies \(G^\mathsf{T}JG=24k\), \(G^\mathsf{T}H(G)G=6p\), and \(x^\mathsf{T}Jx=24k^3>0\). Thus \(x\) is the real score at its cubic height scaled by \(12k>0\). The checker also recomputes \(\det H(x)=-(12^{12}/64)k^{12}Q^2\) directly.

The two Cramer columns \(u,v\) come from the leading \(12\times12\) block of \(H(x)\). Each entry of \(H(x)u,H(x)v\) is divisible by \(Q\). Let \(P=v_{13}\) in zero-based coordinates. The last two coordinates of \(u,v\) are \((6P,0),(0,P)\), and the leading block determinant is \(241864704\,k^8 P\). The checker extracts \(A=u^\mathsf{T}Ju/(24k^2)\) and \(B=\det([u,v]^\mathsf{T}J[u,v])/(48k^4P^2)\) by exact polynomial division. On both full intervals the cleared polynomials \(P,-A,B\) have positive coefficients. At a root the two columns therefore span the kernel, and the \(2\times2\) restriction of \(J\) is negative definite. The matching quadrics would require the imaginary part to lie in that kernel and have the same strictly positive \(J\)-value as \(x\), excluding a complex rank-at-most-two matching. [Matching quadrics](SpectralCubic.lean)

The Python checker verifies the specialized polynomial identities and signs by exact integer arithmetic in python-flint 0.9.0. The Lean module proves the general implication from the kernel form to exclusion of a rank-two lift. [Exact polynomial checker](SharedSingletonImaginarySurface.py) · [Lean fixed-form implication](CommonImaginaryQuadrics.lean)

Run from the repository root.

    python -m pip install python-flint==0.9.0
    python -B -OO research/MDO4/SharedSingletonImaginarySurface.py
