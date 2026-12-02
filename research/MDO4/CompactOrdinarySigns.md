# Ordinary six-axis signs with shared five-axis faces

`CompactOrdinarySigns.evaluate_pos` has the strict budget statement of
`CompactChamberSigns.evaluate_pos`, with the same set of 88 rows. The
modular proof substitutes the corresponding compact five-axis sign in
each affected chamber proof. Lean checks all 125 changed declarations
in dependency order. The entry uses 6,055 local declarations compared
with 7,289 before substitution. Its axioms are `propext`,
`Classical.choice`, and `Quot.sound`.

The pure source assembly uses two stages. The first contains the
dependencies of `CompactFiveSigns.evaluate_pos`. It includes the
conditional six-axis proofs that supply the five-axis faces. The second
contains the remaining declarations and calls `CompactFiveSigns.evaluate_pos`
at each former five-axis sign call site. It concludes with the public
ordinary sign interface.

Run `CompactOrdinaryAudit.lean` under Lean 4.33.1 with
`MDO4_COMPACT_ORDINARY_INVENTORY` set to an output directory. The audit
checks the actual proof dependencies and records the sources of the
original and the two compact stages. `root.tsv` also contains the
unmodified declaration inventory of the compact ordinary entry. To split
a source inventory of an enclosing proof, run the following command with
that proof's declaration inventory and the audit's output directory.

```sh
python CompactOrdinarySource.py ordinary-inventory \
  --root-inventory enclosing-proof.tsv --stages source-stages
```

Render `early.tsv` and then `late.tsv` using the original module import
order for each stage and each module's original source order. Apply
`replace_sign_calls` from `CompactOrdinarySource.py` to the late proof
blocks. At the late import-order position of `CompactOrdinarySigns`,
emit `PUBLIC_ENTRY` from the same script as the ordinary source
interface. The pure source uses the original chamber theorem names.
The selector also retains the local `vector_three_two` and `sixth`
simplification lemmas used by the three-axis and mixed-cap proof scripts.

The matched source inventories contain 4,842,387 original UTF-8 bytes
and 4,421,870 compact UTF-8 bytes before assembly formatting, a decrease
of 420,517 bytes. Run `CompactOrdinarySource.py` with the audit output
alone to measure these source lines. Pass `--sources` if additional
source directories are needed to match the compiled declaration ranges.
The modular assembly and dependency audit take 24.09 and 27.48 seconds.
