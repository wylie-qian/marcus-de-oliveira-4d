# Arithmetic section tables in standalone candidates

`GaleStandaloneSections.py` replaces the inlined section tree in an assembled candidate with the signed Gale evaluation and a balanced radix decoder. It keeps the four-, five-, and six-axis families in their existing order and calls the decoder with each row's original `axes`. The 216 coefficient tables are recovered in increasing address order, and each `Term.powers` uses the same bit-addressed lambda as the tree.

`GaleFastSectionDecode.table_eq` identifies the decoder with `GaleSectionValue.table` for every axis map. At each digit, if `c = (q + 128) % 256 - 128`, then `(q + 128) / 256 = (q - c) / 256`. Pattern matching on the quotient forces the integer before the next digit. `GaleSectionValueChecks` verifies the resulting ordered table against the stored coefficients of every four-, five-, and six-axis row. The symbolic four-axis factor proof checks that the geometric evaluator and the integer factor formulas yield the same radix value, then decodes the factor formula before comparing coefficients.

Run the transformation on the two assembled Lean files with a distinct output directory.

```sh
python research/MDO4/GaleStandaloneSections.py OUTPUT CANDIDATE_H2.lean CANDIDATE_PARENT.lean
```

| Existing candidate | Shared tree | Arithmetic tables | Saved |
| --- | ---: | ---: | ---: |
| Remaining H2 | 2,642,729 B | 2,596,501 B | 46,228 B |
| Four-dimensional parent | 2,686,204 B | 2,639,976 B | 46,228 B |

On the pinned Lean 4.33.1 build, all fourteen symbolic factor identities from `FourFactorTables` took 149.42 seconds with the default `cbv` limit. In a separate 64.07-second run, the first deletion from `FiveSectionDeletion` and the first Kronecker check from `SixKroneckerBatch0` passed at their original parameters. Both replays used the transformed candidates' original axis tables. The replayed identities depend only on `propext`, `Classical.choice`, and `Quot.sound`. The decoder equality uses `propext` and `Quot.sound`.

The original `tools/check.sh` at `f5b8921bf814` rejected each complete transformed candidate at the 512 KiB size guard. The checker reported only the size error and did not reach Lean on either full file. The replay times refer to the individual Lean fragments.
