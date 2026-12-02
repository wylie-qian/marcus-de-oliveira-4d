# Recovering the sparse matching tables from a determinant

For \(s=4,5,6\) active axes, let \(q\) be the signed integral section normalized by
\(q(0)=1\). Its degrees in the individual variables are at most three. In all 216
tables the signed coefficients fit in \([-78,78]\). Evaluate the section at
\(x_i=256^{4^{s-1-i}}\), with \(i\) starting at zero. A monomial with exponent
vector \(\alpha\) occupies digit \(\sum_i\alpha_i4^{s-1-i}\). The reduced
Hessian determinant at this point is \(-1296K(x)^2 q(x)^2\). Its magnitude
determines \(|q(x)|\), and \(q(x)\equiv1\bmod256\) determines its sign.
Reading a digit by \(((v+128)\bmod256)-128\), then replacing \(v\) by
\((v-\mathrm{digit}(v))/256\), recovers the coefficients in lexicographic
order. [Reduced Hessian](ReducedHeightValue.lean) · [Signed root and digit identities](SectionRootDigits.lean)

The Python check constructs the original fourteen-by-fourteen Hessian at each
encoding point. It verifies the integer square root and division exactly, checks
that the signed digits end within the degree box, and compares every sparse
table with its stored exponents and coefficients. It reproduces 3,197 entries
on 40 four-axis rows, 15,621 on 73 five-axis rows and 57,691 on 103 six-axis
rows. The SHA-256 of the ordered results is
4bd77e1055cf36ec591731c8d47024b170376f7a90484a249cfcb8103e72389a.
The script uses python-flint for exact integer determinants. [Reproduction script](SectionRootDigits.py)

The theorems `four_zero` and `six_five` separately use the Lean kernel to check
the end-to-end table equality for four-axis row 0 and six-axis row 5 using the
reduced Hessian. The general Lean lemmas prove signed-root orientation and
digit inversion under their stated determinant and coefficient hypotheses.
The remaining 214 table comparisons in this experiment have the Python check.
The standalone source and time limits still apply to both original tasks.
[Two kernel-checked rows](SectionRootDigitsCheck.lean) · [Proof status](ProofStatus.md)

```sh
python -E -s -B -OO research/MDO4/SectionRootDigits.py
```
