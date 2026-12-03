# A cubic proof for the shared-singleton section

The six-axis row with index 5 has axes `(0,1,2,3,7,9)` and coefficients
$(a,b,c,d,e,f)$ in that order. A strictly violating unitary budget gives
the three principal star bounds $a(b+c), b(a+c), c(a+b)<1$ and the two
harmonic bounds
\[
T_f=(1-a(b+c))(d+f)-adf\ge0,\qquad
T_e=(1-c(a+b))(d+e)-cde\ge0.
\]
For example, the first harmonic bound follows by multiplying
$a(b+c+df/(d+f))<1$ by $d+f>0$. `Row5Budget.evaluate_pos` uses the
principal star and harmonic reserve inequalities for the same unitary
matrix. The scalar proof allows $d,e,f\ge0$ with $a,b,c>0$.

Put $s=a+c$, $B=1+b$, $S=ab+ac+bc$, $u=abc$, and $P=1-S+2u$.
The principal bounds give $P>0$. For instance, if $a\ge 1/2$ use
$P=1-a(b+c)+bc(2a-1)$. If all three coefficients are below $1/2$,
then $S<3/4$. Set $L=a^2+c^2+s+P-u$, so $L\ge a^2+c^2$ since
$s-u=a(1-bc)+c\ge0$.

`Row5Polynomial.value_eq` checks the exact identity
$q=Q_0+dQ_1+d^2Q_2+d^3Q_3$ against the original section table. Write
$R=(e-a)(f-c)$ and $C=1+a+b+c+ab+bc$. The following parts of the
coefficient formulas control the signs.

- $Q_0=BLe^2f^2+Q_0^{\mathrm{rest}}$ with $Q_0^{\mathrm{rest}}>0$.
  Its coefficients in $e,f$ are nonnegative and its constant is
  $B(1+a)(1+c)P>0$. The principal bounds account for each coefficient.
  For example, the coefficient of $f$ is $B(1+c)(2P+E_a)$, where
  $E_a=a^2(1+bc)+a(1-b(a+c))+a(1-c(a+b))\ge0$.
- $Q_3=C+R$ and $Q_2=(1+e)(1+f)Q_3+Z+eR_{10}+fR_{01}+efJ$,
  with $J=1+b-s-S$, $C+J=2+2b-ac>0$,
  $Z=(a+b+c)(2-S+u)+2+S-S^2+3u\ge0$, and $R_{10},R_{01}\ge0$.
  Thus for $R\ge0$ we have $Q_3\ge0$ and $Q_2\ge efR$.
- In $Q_1/B$ viewed as a quadratic in $f$, the coefficients of $1$ and
  $f$ are nonnegative. The coefficient of $f^2$ is
  $(1-s)e^2+(a^2-a+2)e+(a^2+1)(1+c)$. This is at least $1+e$ when
  $e\le a$. For $s\ge1$ the difference is
  $(s-1)e(a-e)+(1-ac)e+(a^2+1)(1+c)-1$.

If $e\le a$ and $f\le c$, these signs give $q\ge Q_0>0$.
The same bound holds when $e\ge a$, $f\ge c$, and $s\le1$.
For $e\ge a$, $f\ge c$, and $s\ge1$, adding $B(s-1)efR$ to
$Q_1$ cancels its top $e^2f^2$ term and leaves nonnegative
coefficients in $e,f$. Since $0\le R\le ef$, we obtain
\[
q\ge Q_0^{\mathrm{rest}}+efR\left[d^2-B(s-1)d+BL\right]>0.
\]
The bracket is nonnegative by completing the square. Indeed
$B\le2$ by $bs<1$, and $B(s-1)^2\le 2s^2\le4(a^2+c^2)\le4L$.

In the mixed case $e\le a$ and $c\le f$, subtract
$d(d+(1+e)f)T_f$ from $q$. The resulting constant is $Q_0>0$ and
the other three coefficients in $d$ are nonnegative. With
$U_a=1-a(b+c)$, the linear coefficient is
$Q_1-U_a(1+e)f^2\ge0$, and the cubic coefficient is
$C+ac-U_a-ce+ef\ge0$. The quadratic coefficient is
\[
Z+C+ac+eA+e^2(f+1)(f-c)+f(H+eN+ef),
\]
where $A=2ab+c^2(1+a+b)+c(a+b)+2(1+a+b)$,
$H=a^2(1+b+c)+3a(b+c)+2bc+2b+2c$, and
$N=a(b+c)-a+2b-c+2$. When $N\ge0$ the remaining sign follows from
$H\ge0$. When $N\le0$, use
$H+eN\ge H+aN=2a^2(b+c)+5ab+2ac+2bc+2b+2c+2a\ge0$.
The other mixed case follows by exchanging $(a,e)$ with $(c,f)$
and using $T_e\ge0$. The polynomial exchange identity is checked over
any commutative ring.

`Row5Positivity.positive` proves the scalar result. `Row5Budget.budgetOn`
combines it with the same section square used by the original budget
dispatcher. This gives a single proof for the shared-singleton section
in place of the 27 rational charts.

Using this result on section 5 reduced the full H2 source from 2,203,480 to 2,130,866 bytes and the four-dimensional parent from 2,246,955 to 2,174,341 bytes. Each saves 72,614 bytes. The H2 proof now reaches 9,888 declarations across 416 modules. The parent reaches 9,939 across 419. Fixed Lean checked both modular declarations at their original types with `propext`, `Classical.choice` and `Quot.sound`. The unmodified registry checker at `5e4a62190f81` still rejects both standalone sources at its 512 KiB size limit. The SHA-256 digests are `677bbfd33f8a242898d65be9dd90d69652cb840ef602336abb5a92c6e2241264` and `2f3758b32b5f3af2b151c75d174192e9fbd7501eaf80a8a10d50c4c438c0f69e`. [Original section dispatch](SixVerifiedBudgets.lean)
