# A principal block with three singletons and two crossed pairs

The seven-contact class with positive ordinary axes
\((0,3,4,5,8,9)\) satisfies the support inequality for every
four-dimensional unitary. The axis indices refer to the zero-based
CONTACTS order. Write \(a,b,c,d,e,f>0\) for the six block coefficients
and \(\tau=-\mathbb E_U e_+/2\). After normalizing the exceptional
coefficient to one, a strict violation would give a total ordinary
cost below \(2\tau\). A spectral gap must also satisfy \(Q=0\).
[Gap coordinates and spectral equation](HoldenAxes.md)

On this strict budget the DCF bounds give the nonnegative polynomials
\(b+f-abf\), \(c+f-acf\), and \(b+c+f-a(b+c)f\).
The CCF bound for \(b,c,f\) holds with \(a\) added to either
singleton coefficient, using the DCF bound for the other singleton.
The CFF bound for \(c,e,f\) also holds with \(a\) added to \(e\),
using the DCF bound for \(a,c,f\). These statements follow by clipping
the appropriate block root and transferring its coefficient.
Both the ordinary CFF cost polynomial and its spectral variant apply
after this operation.
[DCF and CCF costs](HoldenChambers.md) · [CFF costs](HoldenCrossedBudget.md)

The exact identity expresses the matching polynomial on this slice,
divided by its positive integer content, as a coefficientwise
nonnegative remainder plus 174 positive rational multiples of
monomials times the indicated generators. The generators are the cost
polynomials above, squared differences of coefficients, positive
factors of proved proper slices of size at most four, and products
of these polynomials. Strict positivity follows from the constant
test in the chamber verifier on the whole nonnegative orthant.
The checker confirms every cost label in the stabilizer of the
exceptional gap and reconstructs the target and all proper slices
from the exact matching-polynomial interpolation.
[Exact verifier](HoldenChambersCrossed.py) · [Rational data](HoldenChambersCrossed.json)
