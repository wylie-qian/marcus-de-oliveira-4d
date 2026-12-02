# Two crossed masses after principal compression

This certificate covers six-axis row 8, with coefficients \((a,b,c,d,e,f)\) on axes \((0,1,2,7,8,9)\). For \(c<1\), the six principal charts excluding the large-\(c\) chart suffice. Grouping all terms of positive \(f\)-degree by their powers of \((d,e,f)\) gives 12 distinct primitive polynomials in \((a,b,c)\). Each has nonnegative cleared coefficients on the six charts. The constant \(f\)-slice is the positive five-axis matching factor of row 3. [Chart coverage](ThreePrincipalCrossed.lean) · [Small-parameter sign](SixCrossedSmallSign.lean)

For \(c\ge1\), let \(u=1-c(a+b)>0\), \(X=ca/u\), \(Y=cb/u\), \(s=c-1\), \(D=d/u\), \(E=e/u\), and \(Z=1+X+Y=1/u\). The true principal unitary products pay for the removed masses. The same unitary supplies the crossed cost for \((c,D,E)\) on the projected budget. Thus

\[
\delta=(1+D)(1+E)+c(1-DE)>0,\qquad
\psi=(c^2+c+1)(D+E)+c+1-(2c^2-c-1)DE>0 .
\]

Write the original polynomial as \(q_0+f q_1+f^2 q_2\). Two integer identities suffice on this chart. The polynomial

\[
2c^4 Z^8(q_1-q_0)-2Z^4s^5DE\,\delta
-Z^3(3+2X+4Y)s^3DE\,\psi
\]

has 1,674 nonzero coefficients, all positive. The second polynomial \(c^4 Z^8 q_2\) has 1,690 nonzero coefficients, all positive. The identities use interpolation in \(X\) and Kronecker evaluation on the other four variables. They include the boundary \(s=0\). Recombination gives \(q=(1+f)q_0+f(q_1-q_0)+f^2q_2>0\). [Unitary compression](ThreePrincipalCrossed.lean) · [Two positive generators](CrossedChartSign.lean) · [Linear term](SixCrossedLarge1.lean) · [Quadratic term](SixCrossedLarge2.lean) · [Strict original sign](SixCrossedRow8.lean)

Run `python -E -s -B research/MDO4/SixCrossedData.py OUTPUT_DIRECTORY` to reproduce the seven generated Lean files. The generator uses only the Python standard library and the signed integer section already in the repository. [Generator](SixCrossedData.py)
