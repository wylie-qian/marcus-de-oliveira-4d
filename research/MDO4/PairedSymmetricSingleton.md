# The symmetric singleton slice of section 2

Consider the section on axes $(0,1,2,3,4,9)$ with ordinary coefficients $(a,b,c,d,e,f)$. For $0\le a,b,c\le1$ and $d=e>0$, every positive root in $f$ is excluded by the matching quadrics.

Put $D=1+d$, $F_0=d^2-(1+b)(1+c)$ and $F_1=(1+b+c)D^2+(2d+1)bc$. Substituting $e=d$ factors the section polynomial as $(F_1-fF_0)R$. The certificate clears positive denominators under $a=x/(1+x)$, $b=y/(1+y)$ and $c=z/(1+z)$ and gives $R>0$ by its coefficients. A positive root therefore requires $F_0>0$ and has the unique value $f=F_1/F_0$. This includes $a=b=c$, where $d>1+a$ and $f=(1+2a)+2(1+a)^2/(d-1-a)$. The full section polynomial is symmetric in $d,e$.

Write $H$ for the matching Hessian, $J=H(\boldsymbol 1)$ and $g$ for the fourteen gap coordinates. The quadratic and cubic height invariants on this slice are $k=1+ab+ac+bc+(1-a)f>0$ and $p=abc+D^2+f$. Define $K=kF_0$ and $P=pF_0$ after substituting $f=F_1/F_0$. The normalized common height is $M=P/K$.

The pencil $H(m\boldsymbol 1-g)$ at $m=M$ has a common Hessian and height-shift kernel vector. Set $T=d(D+c)$, $A=-(1+b)(D+c)$ and $B=d(c-b)$. The vector is

$$
u=(0,0,A,0,B,0,0,A-T,-T,B-T,F_0,T-B,0,T).
$$

The certificate verifies both annihilation identities directly and gives $u^{\mathsf T}H_f u=-2F_0^2$, where $H_f$ is the Hessian of the $f$ gap direction. Let $A_{12}$ be the restriction to the first twelve coordinates in a basis with four elementary height pivots and eight neutral vectors. Let $B_{13}$ extend this basis with $\boldsymbol 1$. The exact identities after denominator clearing are

$$
\begin{aligned}
F_0^3 K^4\det A_{12}(M)&=d^2(D+c)^2F_0\,U V^2,\\
F_0^3 K^2\,\left.\frac{\partial}{\partial m}\det B_{13}(m)\right|_{m=M}
&=-2d^2(D+c)^2K\,U C.
\end{aligned}
$$

The three polynomial factors $U,V,C$ are strictly positive. To check this, order $b,c$. Put the smaller equal to $y/(1+y)$ and the larger equal to $(y+(1+y)z)/((1+y)(1+z))$. Write $d=1+\min(b,c)+t$. The variable $t$ is strictly positive. The homogeneous charts for $x,y,z$ include the endpoints zero and infinity, where a factor retains the lowest or highest exponent in that variable. When the smaller coefficient is one, take $z=0$ to represent both coefficients equal to one. The certificate checks nonnegative coefficients in both orders and a surviving positive term on each endpoint face, including $b=c$.

Every vector in $\ker H(M\boldsymbol 1-g)$ can be shifted by a multiple of $u$ so that its last two coordinates are equal. It then belongs to the span of the thirteen columns defining $B_{13}$. Since $A_{12}(M)$ is invertible, any nonzero kernel of $B_{13}(M)$ is one-dimensional with representative $w=(-A_{12}^{-1}b,1)$, where $b$ is the last column above the diagonal. At such a root the derivative of the determinant is $\det A_{12}(M)$ times the quadratic height form of $w$ in this basis, by the Schur complement. Its negative sign gives $y^{\mathsf T}Jy\le0$ for all $y$ in the full Hessian kernel, including the neutral direction $u$.

For a genuine complex rank-at-most-two matching score with real part $h=M\boldsymbol 1-g$, the matching quadrics require $H(h)y=0$ and $y^{\mathsf T}Jy=h^{\mathsf T}Jh=2k>0$. This contradicts the kernel sign. [Matching quadrics](SpectralCubic.lean) · [Height-sign exclusion](CommonImaginaryQuadrics.lean)

The checker uses the Python standard library and the existing section and matching tables. Sparse monomials have six independent eight-bit exponent slots, and multiplication checks a total degree bound below 256 before adding their addresses. Thus no exponent carries into a neighboring slot. Coefficients are ordinary signed integers. Each determinant identity is checked as a full polynomial equality.

```sh
python -E -s -S -B -OO research/MDO4/PairedSymmetricSingleton.py
```
