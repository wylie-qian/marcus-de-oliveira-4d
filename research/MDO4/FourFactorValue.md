# Four-axis formula values

`FourFactorValue.value_of_decoded` evaluates the radix-generated sparse table over any commutative ring. For each of the fourteen rows, it checks that the decoded table and the factored formula have individual degrees at most three. At the integer point with coordinates $B^{4^i}$, their values agree, where $B$ exceeds the sum of their coefficient bounds. The checked Kronecker identity gives the polynomial equality over the integers. Evaluation in the requested ring gives the result. A separate lemma checks the arithmetic expression against the original factored formula.

The original proof replay used the same fourteen formula-generated tables, the original `cbv` conversion and `ring`. It completed in 108.39 seconds with a peak Windows working set of 4,169.3 MiB and peak commit of 9,499.7 MiB. The replacement compiled in 33.67 seconds with a peak working set of 3,701.0 MiB and peak commit of 8,938.0 MiB. Both isolated runs used one Lean 4.33.1 thread and `--memory=6500`.

At the standalone call site, `factor_table_eq` rewrites the row to its decoded form. The new theorem then supplies the arbitrary-ring equality used by the positivity proof.

The original H2 prefix through `FourFactorTables` also checked with the replacement in place. It took 202.16 seconds under the same memory setting and reached 5,641.0 MiB working set and 10,776.5 MiB commit. The exact `value_eq_factoredPolynomial` declaration reported only `propext`, `Classical.choice`, and `Quot.sound`.
