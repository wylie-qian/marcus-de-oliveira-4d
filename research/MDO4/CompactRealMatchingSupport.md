# A quadratic bound for real centered limits

Let (H) be the matching cubic Hessian in the fourteen independent permutation coordinates. The matching coordinates (z) of a complex rank-at-most-two matrix satisfy (H(z)z=0). In the zero-based basis order, set

\[
\begin{aligned}
P(z)={}&(z_5-z_6)
 (z_0-z_1-z_2+z_3+z_4-z_5+z_6+z_7-z_8+z_{10}-z_{12}-z_{13})\\
 &+(z_7-z_8)(z_{13}-z_{10}).
\end{aligned}
\]

The sum of the first two components of (H(z)z) equals (2P(z)). The four linear factors in (P) annihilate every constant vector. Consequently (P) vanishes on centered product arrays from rank-at-most-two matrices, in every row and column order. Its homogeneity also gives (P(-z)=P(z)). [Matching quadrics](SpectralCubic.lean) · [Checked identity](CompactRealMatchingSupport.lean)

Suppose the centered products converge to a real array (v) with (v_sigmaleq 0). The gaps (g_sigma=-v_sigma) belong to the finite-dimensional block space because the real gaps of the approximating matrices do. The same statement holds after every joint row and column relabeling. If the unitary expectation of (v) is positive, the block cone provides a negative exceptional ray. Relabel the gaps and the unitary to send that ray to the canonical reference. The gap is then (g=mu e+sum_i x_i T_i) with (mu>0) and (x_igeq0). The finite check of the four linear factors gives

\[
P(g)=(mu+x_5+x_{10})(mu+x_3+x_7)
  +x_6(mu+x_3+x_5)+x_{11}(mu+x_6+x_7+x_{10})>0.
\]

Here (P(g)) reads the fourteen basis entries of the relabeled gap. Continuity gives (P(g)=0) by applying the same relabeling to the original sequence. This proves the upper bound on its limiting unitary expectation, including limits with zero ordinary coefficients. [Block cone](CompactContactCone.lean) · [Gap coordinates](BlockGapCoordinates.lean) · [Lean limit theorem](CompactRealMatchingSupport.lean)

The half-plane argument uses the bound directly on its real subsequential slopes. Its forward proof needs only convergence of the centered arrays. The original proof via real matrix representatives and the Hermitian determinant interval remains available separately. [Half-plane limit](HalfPlaneLimit.lean) · [Hermitian proof](ContactLimit.lean)
