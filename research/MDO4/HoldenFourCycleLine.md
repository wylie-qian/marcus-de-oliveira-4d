# The equal four-cycle slice

Let \(g=e+t\sum_s R_s\), where \(s\) ranges over the six four-cycle
labels of the Holden replacement and \(t\ge0\). Their coordinate
directions have zero value at the identity, so this line has
\(g_{1234}=2\). The exact restriction of the degree-nine polynomial is
\[
 Q(g)=4(1-t)(1+2t)^2(4t^2+3t+1)^3 .
\]
The ten interpolation samples are sufficiently close to \(e\) to
select the positive square root in the classical certificate.
The only nonnegative zero is \(t=1\).
[Classical certificate](IsoclinicGlobalClassical.md) · [Exact checker](HoldenFourCycleLine.py)

At \(t=1\), \(K(g)=38\) and \(C(g)=228\). The spectral cubic would
give the real score \(h=2\mathbf1-g\). Its Hessian has a principal
twelve-by-twelve minor of determinant \(-49152\), obtained by
deleting zero-based indices \(11,13\). In the matching basis the
kernel is spanned by \(u\) with \(u_6=u_9=u_{11}=1\) and \(v\) with
\(v_6=v_8=v_{13}=1,\ v_{12}=-1\), with all other entries zero.
If \(h+iy\) were a complex score array, the matching equations
would give \(H(h)y=0\) and \(H(y)y=H(h)h\).
For every \(y\) in the displayed kernel, the zero-based coordinate
\(1\) of \(H(y)y\) is zero. The same coordinate of \(H(h)h\) is
eight. This rules out a spectral gap anywhere on the line, including
the zero of \(Q\).
[Matching equations](SpectralMatching.lean) · [Spectral equation at \(K=0\)](HoldenAxes.md)

The exclusion also holds in an open neighborhood of this gap in the
real block space. For \(y=\alpha u+\beta v\), coordinate zero of
\(H(y)y\) is \(-2(\alpha^2+\alpha\beta+\beta^2)\). Hence a sequence of
spectral scores with real parts approaching \(h\) cannot have
unbounded imaginary parts. Dividing such imaginary parts by their
norms and taking a limit would produce a unit vector in the real
kernel with \(H(y)y=0\). A bounded sequence of imaginary parts would
instead give a solution of the excluded kernel equation at \(h\).
The map from gaps to real scores is continuous near this point
because \(K(g)=38\).

## An independent bound on the six costs

Write \(p_i=q_i^2,\ s_i=r_i^2\) for the coordinates of the two unit
quaternions of a real proper rotation. Use \(E_2(p)=\sum_{i<j}p_ip_j\)
and \(P=\prod_i q_i+\prod_i r_i\). Pair the six four-cycle masses
by their complementary column pairs. For each
\(\{i,j,k\}=\{1,2,3\}\) the two signed minors, up to signs, are
\((q_0q_i-q_jq_k)\pm(r_0r_i-r_jr_k)\). This is the signed
minor formula for one pair and its two cyclic relabelings.
Thus their squared masses sum to
\[
 \sum_s r_s=2(E_2(p)+E_2(s)-6P),\qquad
 2\tau=4P-2p\mathbin{\cdot}s .
\]
[Spin identities](SpectralOrbit.lean)

For any two probability vectors \(p,s\) of length four,
\[
 E_2(p)+E_2(s)+p\mathbin{\cdot}s
 \ge8\!\left(\sqrt{\prod_i p_i}+\sqrt{\prod_i s_i}\right).
\]
To see this, first let \(p\) have maximum at most \(3/4\). Then
\(\|p\|^2+8\sqrt{\prod p_i}\le3/4\).
At an interior maximum, differentiating along coordinates of fixed
sum shows that there are at most two distinct positive entries
\(u,v\) and, if distinct, \(uv=2\sqrt{\prod p_i}\).
The multiplicities two and two are impossible. One and three give
\((4/7,1/7,1/7,1/7)\), up to permutation, with value \(5/7\).
The equal vector gives \(3/4\). A zero entry gives value
strictly below \(3/4\) by \(\sum p_i^2\le(\max p_i)\sum p_i\).
On the face with an entry \(3/4\), an interior maximum among
the three remaining entries has either all three equal or a
singleton \(u\) and a repeated \(v\). The second case forces
\(uv=2\sqrt{(3/4)uv^2}\), hence \(u=3\), which is impossible.
The equal remaining entries give \(3/4\). This proves the claimed
bound throughout the truncated simplex. If both vectors belong
to it, the desired inequality follows from
\[
8\!\left(\sqrt{\prod p_i}+\sqrt{\prod s_i}\right)
+\tfrac12\|p-s\|^2\le\tfrac32-\tfrac12\|p+s\|^2\le1 .
\]

If \(p\) instead has an entry \(m>3/4\), then
\(8\sqrt{\prod p_i}\le8\sqrt{m(1-m)^3/27}\le m(1-m)\le E_2(p)\).
For any \(s\), \(8\sqrt{\prod s_i}-E_2(s)\le\min_i s_i\).
Indeed if its minimum \(n\) is positive, let \(b\) be the geometric
mean of its other three entries. The arithmetic-geometric mean
inequality gives \(E_2(s)+n\ge n^2+6nb+3b^2\).
On subtracting \(8\sqrt{nb^3}\) and dividing by \(n^2\), the lower
bound becomes \((z-1)^3(3z+1)+2\ge0\) for \(z=\sqrt{b/n}\ge1\).
When \(n=0\) the inequality holds directly. Now use
\(p\mathbin{\cdot}s\ge\min_i s_i\).

As \(P\le\sqrt{\prod p_i}+\sqrt{\prod s_i}\), the inequality gives
\(\sum_s r_s\ge2\tau\). It is strict when \(\tau>0\). In the
truncated-simplex case equality requires \(p+s=(1/2,\ldots,1/2)\)
and equality in both stationary bounds, forcing \(p=s\) uniform.
In the large-entry case equality requires \(p\) to be a coordinate
vector and \(s\) a different coordinate vector. Both give
\(\tau\le0\). Row sign changes preserve all masses and handle
improper rotations. The bound extends by linearity to complex
unitaries by their two-real-law decomposition. In particular the
strict failure budget excludes \(t\ge1\) on the equal four-cycle
line whenever \(\tau>0\).
[Two real block laws](RealSupport.lean)

~~~sh
python -E -s -B -OO HoldenFourCycleLine.py
~~~
