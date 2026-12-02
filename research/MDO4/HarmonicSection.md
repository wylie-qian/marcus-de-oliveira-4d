# Two harmonic six-axis sections

Rows 1 and 6 of `SixSectionData` have the ordinary axes `(0,1,2,3,4,7)` and `(0,1,2,3,7,10)`. Both contain three principal axes and the pair `(3,7)`. On the full open support, write \((b,c,a,y,f)\) for the coefficients on axes \((0,1,2,3,7)\). The principal product bounds and the singleton/crossed square-root inequality for the same unitary give

\[
a\left(b+c+\frac{yf}{y+f}\right)<1.
\]

Let \(u=1-a(b+c)\), \(h=yf/(y+f)\), \(t=ah/(u-ah)\) and \(r=y/f\). All four are positive. The identities \(y a(1+t)=ut(1+r)\) and \(f a(1+t)r=ut(1+r)\) give both original coefficients, with positive denominators. [Unitary bounds and parameters](HarmonicPrincipalBudget.lean)

For each power of the sixth coefficient, multiply its five-variable polynomial by \([a(1+t)]^D r^C\). Here \(D\) bounds the joint degree in \(y,f\) and \(C\) bounds the degree in \(f\). The cleared polynomial is a sum of positive integer multiples of monomials times powers of \(u\) times three-variable principal polynomials. Seven principal charts prove the signs of those polynomials. The constant slice of each row contains a strictly positive term. The remaining spectator coefficients are nonnegative. Coordinate permutations, degrees, and the reconstruction of each original row are checked in Lean. [Clearing identity and signs](HarmonicSection.lean) · [Principal charts](PrincipalCharts.lean) · [Row 1](SixHarmonicRow1.lean) · [Row 6](SixHarmonicRow6.lean)

The command `python -E -s -B research/MDO4/SixHarmonicData.py OUTPUT_DIRECTORY` reconstructs the 38 Lean sources from the two integer sections. There are seven spectator coefficients and 86 additional principal polynomials after reuse of rows 0 and 7. The original budget specifies its exact positive support. The five-axis theorem covers every coordinate boundary of these two six-axis supports. [Generator](SixHarmonicData.py) · [Interior budget implication](SectionBudget.lean) · [Five-axis theorem](EightMaximizers.lean)
