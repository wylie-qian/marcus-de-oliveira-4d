# Cached Laurent numerator evaluation

`LaurentFastValue.evaluate` computes a `LaurentSection.Chart` numerator
at an integer point. Its cache holds the powers of each named factor
that occur in the cleared monomial table. The evaluator uses these
powers in each monomial and accumulates the sum in a tail-recursive
pass. `evaluateWithCaps` accepts explicit capacities and computes any
uncached power on demand.

`evaluate_eq` and `evaluateWithCaps_eq` identify the resulting integer
with `LaurentSection.cleared.value`. A coefficient sign can use this
evaluator with `SectionExpression.checkNonnegativeAtWith`. The soundness
theorems use the evaluation equality alongside the explicit degree and
coefficient bounds.
