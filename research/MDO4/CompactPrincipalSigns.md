# Principal-chart signs without expanded coefficients

The 145 principal polynomials used by the harmonic, three-principal and small crossed sections have 1,003 chart checks in total. Each projective chart writes the original coordinates as numerator polynomials divided by a positive common denominator. The degree-`D` numerator evaluates to the original polynomial multiplied by that denominator to the power `D`. [Homogeneous numerator identity](ProjectiveSection.lean)

For a weak sign, check all coefficients of the numerator on the nonnegative chart orthant. For a strict sign, subtract one from the numerator before the same check. This gives a positive margin even when some chart coordinates vanish. The packed integer test verifies a bound for each coordinate degree and for the absolute coefficient sums. The digit mask therefore sees every coefficient separately. [Chart sign implication](CompactPrincipalSigns.lean) · [Integer sign mask](PackedSignCertificate.lean)

The generator evaluates each original numerator at the integer encoding point and compares it with the value of the previously kernel-checked expanded coefficient list. It also tests all signs there. Its packed output stores the original sparse principal polynomials with a common dictionary and reconstructs them using the Lean decoder. Across all 45 input files, the original source uses 1,998,218 UTF-8 bytes with LF line endings. The 45 generated files and their dictionary together use 68,966 bytes. These counts exclude the shared sign lemmas and decoder in both representations. [Generator](CompactPrincipalSigns.py) · [Sparse decoder](SparseTermEncoding.lean)

The fixed Lean kernel checked all nine groups of the packed output in 323.6 seconds total on the local machine, including nine Lean process startups. A separate audit checked all 145 original sign types with only `propext`, `Classical.choice` and `Quot.sound`. These are component timings. [Verifier](CheckPrincipalSigns.py)

The following commands regenerate the sources, then rebuild all sign groups in an empty temporary directory and audit them. `MDO4_BUILD` is the local module root containing the compiled research imports, including `CompactPrincipalSigns` and `SparseTermEncoding`, at the repository pins.

```sh
python -E -s -B -OO research/MDO4/CompactPrincipalSigns.py /tmp/mdo4-principal --packed
python -E -s -B -OO research/MDO4/CheckPrincipalSigns.py /tmp/mdo4-principal "$MDO4_BUILD"
```
