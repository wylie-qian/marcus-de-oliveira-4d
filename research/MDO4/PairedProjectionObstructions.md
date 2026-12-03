# Three roots in the paired matching relaxation

For each of the three original six-axis sections below, the signed section polynomial has a simple real root in the small principal budget projection. The height invariant `K` is strictly positive, and all 210 paired Plücker discriminants are nonnegative on the entire isolating interval. The values satisfy the strict principal product bounds and the principal sum bound.

| Row | Coefficients `(a,b,c,d,e,f)` | Open interval for `t` |
| --- | --- | --- |
| 2 | `(1/64,1/4,1/6,1/8,16,t)` | `(225871/6071,65183/1752)` |
| 4 | `(1/6,1/4,t,128,8,1/8)` | `(2666/11081,4763/19797)` |
| 5 | `(1/2,1/4,1/6,t,1/64,32)` | `(39493/6990,35555/6293)` |

Each root violates one coupled cost while keeping other costs from its budget proof.

- Row 2 satisfies the merged harmonic bound $u(d+e+f)-a(d+e)f>0$, where $u=1-a(b+c)$. It violates the CCF bound $(1+d)(1+e)+f(1-de)>0$. [Merged cost](SixPrincipalSingleton.md) · [CCF cost](FiveChamberCosts.lean)
- Row 4 satisfies the ordinary and spectral DFF bounds in the projected variables, including the shifted versions. It violates the DCF bound $d+e-cde\ge0$. [Projected costs](HoldenPrincipalDFFCap.md)
- Row 5 satisfies the second shared-singleton harmonic bound $(1-c(a+b))(d+e)-cde>0$. It violates the first bound $(1-a(b+c))(d+f)-adf>0$. [Shared-singleton costs](HoldenSharedSingleton.md)

These cost signs hold throughout the stated intervals.

The checker reads the signed section polynomial from its original Lean table and computes its exact endpoint signs and derivative bound. It computes the height from the matching cubic as $P/K$. It evaluates the two-by-two rectangles on the real scores multiplied by $K$, and thus computes each paired discriminant multiplied by $K^8$. The 210 choices of two disjoint unordered pairs give every complementary triple. [Paired discriminant identity](PairedMatchingDiscriminant.lean)

On an interval $[l,r]$, the checker obtains a sign from the coefficients of $(1+s)^d p((l+rs)/(1+s))$ for $s\ge0$, with $d=\deg p$. This checks the signs throughout the interval using only rational arithmetic. The strict sign of the derivative and the opposite endpoint signs give exactly one simple root in each interval.

```sh
python -B research/MDO4/PairedProjectionObstructions.py
```
