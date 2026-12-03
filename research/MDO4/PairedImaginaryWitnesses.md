# Imaginary quadratic fibers of three paired-projection roots

The three isolated roots of the paired projection have no complex rank-at-most-two matching realization. The same two components of the matching quadrics give the contradiction in each case. [Root isolators](PairedProjectionObstructions.md) · [Matching quadrics](SpectralCubic.lean)

Write $g$ for the fourteen matching gap coordinates, $k=\tfrac12 g^{\mathsf T}H(\boldsymbol 1)g$ and $P=\tfrac16 g^{\mathsf T}H(g)g$. The real score after multiplication by $k>0$ is $h=P\boldsymbol 1-kg$. If it comes from a complex rank-at-most-two matching with scaled imaginary part $y$, the real and imaginary equations of the matching quadrics give $H(h)y=0$ and $H(y)y=H(h)h$.

The leading $12\times12$ Hessian block is invertible. Take the two kernel vectors $u,v$ whose last two entries are $(1,0)$ and $(0,1)$. For $y=su+tv$, let

$$
U=H(u)u,\qquad V=H(u)v+H(v)u,\qquad W=H(v)v,\qquad R=H(h)h .
$$

Write $[X,Y]=X_0Y_1-X_1Y_0$ and $\Delta=[U,V]$. The certificate checks $\Delta\ne0$. The two equations in coordinates zero and one say $s^2=a+At^2$ and $st=b+Bt^2$, where

$$
a=\frac{[R,V]}{\Delta},\quad
b=\frac{[U,R]}{\Delta},\quad
A=-\frac{[W,V]}{\Delta},\quad
B=-\frac{[U,W]}{\Delta}.
$$

The exact inequalities are $B^2-A>0$ and $2Bb-a>0$. This contradicts

$$
(s-Bt)^2+(B^2-A)t^2=a-2Bb
$$

over the reals.

The checker reads the original sparse section tables and computes the specialized section polynomial $q$ at each of the three intervals. Gaussian elimination and the two-by-two formulas use rational polynomial remainders modulo $q$. Each inverse is checked by multiplication. The two kernel vectors and the remaining quadratic component relations are verified by zero remainders. Positive coefficients after the positive-denominator interval substitution certify the strict signs at the isolated roots.

```sh
python -B -OO research/MDO4/PairedImaginaryWitnesses.py
```
