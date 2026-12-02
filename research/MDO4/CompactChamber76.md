# A computed remainder for six-axis row 76

Let `a,b,c,d,e,f` be the coefficients of axes `(0,3,5,9,10,12)` in that
order. The three nonnegative expressions on a strict unitary budget are

\[
g_0=b+d-abd,\qquad g_1=c+e-ace,\qquad g_2=q_{43}(a,b,c,d,e),
\]

where \(q_{43}\) is the existing five-axis section. Its strict sign is
already available on a smaller budget. Set \(h=adef(1+f)\) and use

\[
w_0=hb(1+c+e),\qquad w_1=hc(1+b+d),\qquad w_2=(1+f)^2.
\]

`CompactChamber76.row76_pos` checks the signs of the coefficients of
\(q_{76}-w_0g_0-w_1g_1-w_2g_2\) from the existing section tables and the
short expressions above. The degree box is `(2,3,3,2,2,2)` and the
arithmetic expression bounds the coefficient mass by 5572. A signed
integer check with 13 magnitude bits checks all 1296 coefficient slots.
The strict term \(w_2g_2\) applies on the entire nonnegative orthant
subject to the strict unitary budget, including zero coordinates.

`CompactChamberCertificate.factor_pos` takes an expression, a positive
multiplier, nonnegative weighted generators, and a strict anchor. The
anchor can be a removed positive constant or one strict weighted
generator. It derives positivity from a kernel check on the computed
remainder. `factor_pos_of_remainder` accepts a separate proof of the
remainder sign and can also use sliced checks. The row-specific
`row76_pos_of_face` takes just the sign of section 43, and `row76_pos`
supplies it using `FiveChamberOrder.evaluate_pos`.

The old row uses 28,959 UTF-8 source bytes, including 23,488 for the
factor, 30 for the multiplier, 3,158 for the 93-term remainder, and 641
for the 15 weighted monomials. The old face declaration and its proof
occupy another 7,506 bytes and are shared with row 69. The replacement
is about 4 KB, plus about 4 KB for the reusable lemma. Under the sparse
table encoder the raw factor, remainder, and face payloads occupy 447,
111, and 208 bytes respectively. The factor and face equal shared
section tables, so those two payloads are already eligible for
deduplication. Computing the remainder removes its payload entirely
and replaces its checked identity with a direct coefficient sign test.

The Python checker reconstructs the exact old certificate and verifies
the short weights, the residual, the packed sign test, and the payload
measurements against the expanded sources.

```sh
python -E -s -B -OO CompactChamber76.py
```

Both Lean modules compile in the fixed Lean 4.33.1 environment. An
axiom audit of the generic sign theorem and both row interfaces reports
`propext`, `Classical.choice`, and `Quot.sound`. The row's declaration
dependencies include the two section tables and the generic sign test.
