# Open neighborhood of the nonlinear-witness spectrum

There is an open neighborhood of

\[
c^0 = (7775+8605i,\ 3449,\ -4558-2206i,\ -1395+566i)/10000
\]

in \(\mathbb C^4\cong\mathbb R^8\) on which all genuine unitaries satisfy the
full lifted support inequality. The four complex coordinates vary independently.
The fixed relaxed law of [RelaxedWitness.py](RelaxedWitness.py) continues to
violate the transported facets 53 and 60 throughout a sufficiently small
such neighborhood. Its block and atom constraints depend on the law alone.

The facet calculations use rows \(0,1,2\) in this order. For any chosen row
permutation \(e\), set \(U'_{ra}=U_{e(r),a}\). In the Leibniz expansion
\(w_\sigma(U')=w_{\sigma\circ e^{-1}}(U)\), since the determinant and the
permutation sign both acquire the factor \(\operatorname{sgn}e\).
Substitution in the signed sum transfers the bound to rows \(e(0),e(1),e(2)\)
of \(U\), uniformly on the same neighborhood.

For each spectrum \(c\), write \(V_\sigma(c)=(P_\sigma(c),Q_\sigma(c))\) and
identify this vector with its four real coordinates. The 24 vertices at
\(c^0\) are distinct, their affine span has dimension four, and every facet
has exactly four affinely independent contacts. These properties follow
from the exact facet enumeration. [WitnessSpectrum.py](WitnessSpectrum.py)

## Persistence and completeness of the facets

For each facet, take the three differences of its contact points relative to
the first contact. Their cofactor vector defines a continuous nonzero normal
near \(c^0\). Choose its sign and a constant scaling to agree with the base
normal. The corresponding height is its evaluation at the first contact.
All 20 noncontact gaps are strict at \(c^0\), so the same four contacts define
the facet nearby. Distinct vertices and full affine span also persist.

If new facets existed at spectra approaching \(c^0\), choose four affinely
independent contacts of each new facet. Pass to a subsequence with the same
four permutation labels and convergent unit normals. The four limiting
vertices lie on a common supporting face at \(c^0\), which is contained in
a base facet. Each base facet has exactly four contacts, so the limiting
vertices are exactly those four and remain independent. At nearby spectra
those four points determine a unique hyperplane, the transported base facet.
This gives the entire list on a common open neighborhood.

## Stability of the certificate coefficients

For 65 base facets, the support gap times total mass is an exact positive
combination of quadratic generators on the signed weights. Let \(A\) span
the positively weighted generators and let \(E\) evaluate a quadratic at the
four contact unit masses. All generators of \(A\) vanish under \(E\). Let
\(K\) be the linear span of singleton and pair block masses times total
mass. The perturbed homogenized gap belongs to \(K\cap\ker E\), because the
lifted coordinates are sums of singleton, pair, and complementary singleton
moments. The exact identity \(\dim(A+K)=\dim A+\dim E(K)\) proves
\(K\cap\ker E\subseteq A\). Choose a finite-dimensional linear right inverse
on \(A\). Small changes in the gap lift to small coefficient changes, and
the positive coefficients remain positive. The base certificates suffice
for 48 such rank checks. Sixteen more use the small supplemental positive
decompositions. [WitnessNeighborhood.json](WitnessNeighborhood.json)

Facet 44 has contacts `1234`, `1243`, `2134`, and `2143`. In its first two
positions the contacts assign columns 0 and 1 in either order. The two
possible \(P\) values differ by \(c_0-c_1\), since their product terms agree.
The real normal \((\Im(c_0-c_1),-\Re(c_0-c_1),0,0)\) continuously defines this
transported facet with the same orientation. Its gap thus lies in the
smaller \(K_P\) spanned by the row 0 singleton masses and row set \(\{0,1\}\)
pair masses times total mass. The original certificate gives the required
exact rank identity with \(K_P\).

For each of the six quaternion facets, all 20 noncontact gap components lift
linearly to the fixed Gram bases. Their positive definite matrices remain
positive definite under the induced small changes. Since there are finitely
many planes, intersect the neighborhoods for all 71 and for the two strict
excesses of the fixed relaxed law. [QuaternionFacet.md](QuaternionFacet.md)

Run `python -E -s -B -OO WitnessNeighborhood.py` from this directory. It
invokes the exact base-spectrum check, verifies all 16 supplemental
identities, and performs each of the 65 rank checks. The quaternion verifier
checks the six Gram-span certificates. These finite checks yield the common
open neighborhood by the continuity argument above.
