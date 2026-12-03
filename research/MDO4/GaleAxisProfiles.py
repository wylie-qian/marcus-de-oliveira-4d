"""Verify the leading quartic on each of the thirteen ordinary matching directions."""

from itertools import combinations

from flint import fmpq_mat, fmpz_mat, fmpz_mpoly_ctx

from GaleMatchingPolynomial import (
    BASIS, BLOCKS, FOUR_SETS, LINEAR, MATCHING, PERMS, SLOT,
    complement, linear_value, pairings, quartic, rectangles, require,
)


def direction(axis):
    rows, columns = BLOCKS[axis]
    return tuple(int({PERMS[t][r] for r in rows} == set(columns)) for t in BASIS)


def mixed_rows(scores):
    """Differentiate each quadratic rectangle in the given matching direction."""
    out = []
    for cut in FOUR_SETS:
        a, b, c, d = (SLOT[tuple(sorted(left + right))] for left in pairings(cut)
                      for right in pairings(complement(cut)))
        out.append(tuple(scores[b]*LINEAR[c][i] + scores[c]*LINEAR[b][i]
                         - scores[a]*LINEAR[d][i] - scores[d]*LINEAR[a][i]
                         for i in range(14)))
    return out


def profile(axis):
    """Choose the first four independent mixed rectangles, then express all 35 in them."""
    scores = [linear_value(direction(axis), row) for row in LINEAR]
    require(all(v == 0 for v in rectangles(scores).values()), "Nonzero ordinary rectangle")
    rows = mixed_rows(scores)
    pivots, basis = [], []
    for j, row in enumerate(rows):
        if fmpz_mat(basis + [row]).rank() > len(basis):
            pivots.append(j)
            basis.append(row)
    require(len(basis) == 4, "The derivative does not have rank four")
    for cols in combinations(range(14), 4):
        minor = fmpq_mat([[row[i] for i in cols] for row in basis])
        if minor.det():
            break
    else:
        raise ValueError("No four independent columns")
    transform = fmpq_mat([[row[i] for i in cols] for row in rows]) * minor.inv()
    require(transform * fmpq_mat(basis) == fmpq_mat(rows), "The coefficient maps differ")
    require(all(v.denominator == 1 and abs(v) <= 1 for v in transform.entries()),
            "Non-ternary reconstruction coefficient")
    reconstruction = tuple(tuple(int(transform[j, k]) for k in range(4)) for j in range(35))
    return tuple(pivots), reconstruction, scores[SLOT[MATCHING]]


def verify():
    physical = tuple(direction(a) for a in range(13))
    change = fmpz_mat([[1, *(v[j] for v in physical)] for j in range(14)])
    require(change.det() == 3, "The ordinary directions plus constants do not span the score space")
    u = fmpz_mpoly_ctx.get(("u0", "u1", "u2", "u3")).gens()
    area = u[0]*u[3] - u[1]*u[2]
    nonzero = []
    for axis in range(13):
        pivots, transform, ell = profile(axis)
        slopes = {cut: linear_value(u, row) for cut, row in zip(FOUR_SETS, transform)}
        leading = quartic(slopes)
        require(leading == 12*ell*area**2, f"Incorrect leading quartic on ordinary axis {axis}")
        if leading:
            nonzero.append(axis)
            require(ell == -1, "Incorrect orientation of the square")
        print(f"Axis {axis}: pivots {pivots}, selected matching {ell}.")
    require(nonzero == [1, 11, 12], "Wrong set of exceptional leading squares")
    print("455 null rectangles; every mixed map has rank four.")
    print("Ten leading quartics vanish; the other three equal -12*(u0*u3-u1*u2)^2.")


if __name__ == "__main__":
    verify()
