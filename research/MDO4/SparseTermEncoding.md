# Compact sparse coefficient tables

Each signed monomial is stored as its coefficient and the difference from the
preceding monomial's mixed-radix address. A short common-pair dictionary
handles frequent small values. A backreference copies a run of previous pairs
within the current table. The dimension and the maximum exponent plus one in
each coordinate determine how to recover the original exponent vector. The
Lean decoder returns ordinary lists of `SectionPolynomial.Term` and
`eq_of_same` checks coefficients and exponents position by position.
[Decoder and comparison theorem](SparseTermEncoding.lean)

In the 426-module source snapshot at `5ef374c9f2`, the literal sparse lists
occupy 4,777,715 source bytes. An exact round trip of all 1,048 distinct lists
uses 143,005 packed data bytes, before writing hexadecimal numerals, the
dictionary, dimension bounds and declaration headers. The complete proof
also needs its mathematical argument. A separate determinant construction
can regenerate the main four-, five- and six-axis matching tables.
[Encoder and verifier](SparseTermEncoding.py) · [Determinant construction](SectionRootDigits.md)

The kernel comparisons `face` and `tail` check the 227 terms of divisor 179
and the 137 terms of the middle reciprocal chart's coefficient of crossed
degrees zero and two. The comparison `generator_weights` recovers all 69 monomials and their generator indices in the sixth certificate of `SixTwoSingletonData`. The index is an extra mixed-radix digit. The theorem `tagged_attach` proves that appending and reading this digit preserves every finite index and original coefficient. The command regenerates the three comparisons. Passing Lean
source paths as positional arguments also reports the exact round-trip
size of their literal tables. [Kernel checks](SparseTermEncodingCheck.lean)

```sh
python -E -s -B -OO research/MDO4/SparseTermEncoding.py --sample /tmp/SparseTermEncodingCheck.lean
```
