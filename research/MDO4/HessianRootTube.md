# Inertia along connected Hessian root families

`HessianRootTube.rank_add_index_jump_le` bounds the rank along a continuous family \(A(x,0)\) of symmetric matrices over a preconnected parameter space. Near each parameter \(x\), assume the matrices \(A(x',t)\) are nonsingular for all sufficiently small \(t\ne0\), uniformly in \(x'\) near \(x\). If the negative indices on the two sides of one reference root are \(m\) and \(n\), every root satisfies

\[
\operatorname{rank} A(x,0)+(n-m)\le\dim A.
\]

Each punctured interval has constant negative index. A small fixed displacement stays nonsingular near the parameter, so the side index is locally constant on the parameter space and hence constant. The semicontinuity of the positive and negative indices then gives the rank bound. Reflect the displacement to use a jump in the other direction. `tube_of_det_factor` supplies the punctured intervals when the determinant factors as \(t^kF(x,t)\) with \(F\) continuous and \(F(x,0)\ne0\). [Lean rank bound](HessianRootTube.lean) · [Inertia semicontinuity](SpectralInertia.lean)

## Rational reference data

For each reference in `HessianReferenceData`, take the displacement \(t\) in the direction specified by `SpectralInertia.references`. When its moving coordinates are \((0,)\), the direction is the first coordinate vector. Otherwise the direction equals the reference on the moving coordinates and is zero on the others. The following negative indices use the actual normalized Hessian \(H(C(g)\mathbf1/(3K(g))-g)\).

| Reference rows, starting at zero | \(t=-1/1024\) | \(t=0\) | \(t=1/1024\) | Tangent form on the kernel |
| --- | ---: | ---: | ---: | --- |
| 0, 1, 2, 6, 7, 8, 9, 10 | 7 | 7 | 9 | Negative definite |
| 3, 4, 5 | 7 | 5 | 5 | Positive definite |

The table uses exact rational arithmetic. For the two nonzero displacements, a nonzero diagonal pivot \(p\) splits off the one-dimensional form \(p\), leaving the Schur complement \(D-vv^{\mathsf T}/p\). If the diagonal is zero, a nonzero off-diagonal gives a two-dimensional pivot with one negative index. At zero, the twelve-dimensional principal block and the kernel basis come from the rational reference. For gap direction \(v\), differentiate the height using \(C'=3v^{\mathsf T}H(g)g\) and \(K'=2v^{\mathsf T}H(\mathbf1)g\). The restriction of the Hessian derivative to the kernel has positive determinant and the indicated sign on its first diagonal entry. [Reference points](HessianReferenceData.lean) · [Displacement directions](SpectralInertia.py)
