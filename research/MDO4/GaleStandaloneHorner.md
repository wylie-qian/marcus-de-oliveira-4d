# Horner checks for the packed six-axis sections

`GaleSectionTreeHorner.eval` computes a matching factor on the same power-of-two point as the sparse-term checker. All four children of an internal node occupy one chunk, so the evaluator reads the chunk once and combines the four subvalues by integer shifts. `GaleSectionTreeHorner.measure` also reads the tree directly to compute the coefficient mass and the total degree. The correctness lemmas use the original `SectionTree.terms` definition. [Tree proof](GaleSectionTreeHorner.lean)

`GaleNumeratorSection.Six.Horner.identity_of_checks` turns the two integer comparisons and the degree and radix bound into the real section identity. Its table equality connects the tree to the original `SixSectionData.terms`. In a standalone file whose section tables use `SectionTree.terms`, that equality follows by `rfl`. [Projection check](GaleNumeratorSectionHorner.lean) · [Bounds check](GaleNumeratorSectionHornerBounds.lean) · [Real identity](GaleNumeratorSectionHornerSix.lean)

## Reproduction

Generate the Lean sources from the repository root. Use an isolated build directory containing the compiled `GaleNumeratorSectionHornerSix` and its dependencies, and use the repository’s pinned Lean environment. The generator reproduces the shared coefficient dictionary and writes the compact replacement for `SixSectionData.lean` into that isolated build. [Generator](GaleStandaloneHorner.py) · [Coefficient dictionary](SectionTree.md)

```sh
python -E -s -B -OO research/MDO4/GaleStandaloneHorner.py "$BUILD/MDO4" --packed-preview
```

Compile `SectionTreeData`, `SixSectionData`, `GaleStandaloneHornerData`, groups `GaleStandaloneHorner0` through `GaleStandaloneHorner7`, `GaleStandaloneHornerAll`, and `GaleStandaloneHornerPacked` in that order. Group checks invoke `decide +kernel` separately for each input. `GaleStandaloneHorner.packed_identity` is the entry point with the table defined as a tree. For a build with the original sparse lists, compile `GaleStandaloneHornerOriginal` after compiling the tree equality audit from `SectionTree.py --audit`.

```sh
(
  cd "$OMA_FC" || exit 1
  export LEAN_PATH="$BUILD"
  for module in SectionTreeData SixSectionData GaleStandaloneHornerData \
    GaleStandaloneHorner0 GaleStandaloneHorner1 GaleStandaloneHorner2 GaleStandaloneHorner3 \
    GaleStandaloneHorner4 GaleStandaloneHorner5 GaleStandaloneHorner6 GaleStandaloneHorner7 \
    GaleStandaloneHornerAll GaleStandaloneHornerPacked; do
    src="$BUILD/MDO4/$module.lean"
    lake env lean --threads=1 --memory=6500 -DElab.async=false -DwarningAsError=true \
      --root="$BUILD" -o "${src%.lean}.olean" "$src" || exit 1
  done
)
```

## Kernel timings

These timings use the actual section tables in Lean 4.33.1. Each projection uses the same 69-bit radix and the existing two verified weights.

| Row | Integer comparison | Decoded tree | Horner tree |
| --- | --- | ---: | ---: |
| 0 | First projection | 9.37 s | 4.53 s |
| 0 | Second projection | 8.82 s | 4.46 s |
| 0 | Degree and radix bound | 12.97 s | 4.42 s |
| 34 | First projection | 5.07 s | 3.86 s |
| 34 | Second projection | 4.89 s | 4.17 s |
| 34 | Degree and radix bound | | 3.55 s |

The eight batches covered all 103 packed rows and took 1,282.60 s, including dependency loading in each batch. Recompiling the compact six-axis table, the arithmetic input module, the batches and the unconditional entry took 1,366.49 s from precompiled Mathlib, the tree dictionary and the upstream modules. A separate replay checked `original_identity` against the original term lists. The group and endpoint axiom audits contain `propext`, `Classical.choice` and `Quot.sound`.

The four Horner proof modules occupy 16,383 bytes. The generated inputs, batches and aggregator occupy 7,258 bytes, and the generated packed endpoint occupies 594 bytes. The generator reproduces the existing 56,564-byte tree dictionary byte for byte.
