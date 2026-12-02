"""Check the matching polynomial and matrix identities for ten contacts."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, prod

from HoldenAxes import verify_nonzero_spectral_quadratic
from IsoclinicGlobal import (
    BASIS, CONTACTS, LABELS, PERMS, bracket_coordinates, dot, exceptional_value,
    matrix_product, replacement, require,
)
from IsoclinicGlobalClassical import (
    DEGREE, SCALE, apply_coefficient_transform, certificate_data, determinant,
    falling_factorial_coefficients, lattice, matching_polynomial_value,
)
from QuaternionFacet import spin_entry


BLOCKS = (
    *(((0, j), (0, j)) for j in (1, 2, 3)),
    *(((i,), (i,)) for i in LABELS),
    ((0, 1), (0, 2)), ((0, 1), (1, 3)), ((0, 2), (0, 3)),
    ((0, 2), (1, 2)), ((0, 3), (0, 1)), ((0, 3), (2, 3)),
)


def transpose_action(indices, directions, pencils, shift):
    """Verify the extra symmetry obtained by transposing and exchanging 2,3."""
    _, _, _, observations = bracket_coordinates()
    by_permutation = {p: i for i, p in enumerate(PERMS)}
    exchange = (0, 2, 1, 3)
    moved = [by_permutation[tuple(exchange[p.index(exchange[i])] for i in LABELS)]
             for p in PERMS]
    require(all(exceptional_value(PERMS[i], 1) == exceptional_value(PERMS[j], 1)
                for i, j in enumerate(moved)), "The transposed reference must be preserved")
    action = tuple(indices.index(moved[i]) - 1 for i in indices[1:])
    require(sorted(action) == list(range(13)), "Incorrect action on the thirteen labels")
    change = [observations[moved[i]] for i in BASIS]
    change_t = list(map(list, zip(*change)))
    require(abs(determinant(change)) == 1 and all(sum(row) == 1 for row in change),
            "The change must be unimodular and preserve constants")
    require(matrix_product(change_t, matrix_product(shift, change)) == shift,
            "The change must preserve the constant Hessian")
    for i, (vector, pencil) in enumerate(zip(directions, pencils)):
        target = 0 if i == 0 else 1 + action.index(i - 1)
        require([dot(row, vector) for row in change] == directions[target],
                "Incorrect transposed direction")
        require(matrix_product(change_t, matrix_product(pencils[target], change)) == pencil,
                "Incorrect transposed Hessian congruence")
    return action


def block_directions(indices, directions, pencils):
    e = [exceptional_value(p, 1) for p in PERMS]
    indicators = [tuple(int({p[i] for i in rows} == set(columns)) for p in PERMS)
                  for rows, columns in BLOCKS]
    require(directions[0] == [SCALE*e[i] for i in BASIS], "Incorrect reference ray")
    require(all(value % SCALE == 0 for row in pencils[0] for value in row),
            "The unscaled reference Hessian must be integral")
    vectors, matrices = [directions[0]], [pencils[0]]
    for i, indicator in enumerate(indicators):
        shift = int(i < 7)
        require([indicator[j] for j in indices] ==
                [shift] + [int(i == k) for k in range(13)], "Incorrect ordinary block label")
        vector = [z + shift*e[j] for z, j in zip(directions[i+1], BASIS)]
        require(vector == [2*indicator[j] for j in BASIS], "Incorrect ordinary block direction")
        vectors.append(vector)
        matrices.append([[z + shift*h//SCALE for z, h in zip(row, base)]
                         for row, base in zip(pencils[i+1], pencils[0])])
    for j in range(24):
        weights = replacement([int(i == j) for i in range(24)])
        tau = -weights[indices[0]]
        require(-2*tau == e[j], "Incorrect exceptional expectation")
        require(all(weights[indices[i+1]] == block[j] + (tau if i < 7 else 0)
                    for i, block in enumerate(indicators)), "Incorrect block expectations")
    return vectors, matrices


def triple_orbits(actions):
    pending = set(combinations(range(13), 3))
    while pending:
        triple = min(pending)
        orbit = {tuple(sorted(action[i] for i in triple)) for action in actions}
        require(orbit <= pending, "Triple orbits must be disjoint")
        pending.difference_update(orbit)
        yield triple, len(orbit)


def mixed_polynomial(labels, x, y, z):
    """The seven restrictions with a negative ordinary coefficient."""
    match labels:
        case ("2143", "3412", "4321"):
            return 4*(1+x)*(1+y)*(1+z)*(2*x*y*z-x*y-x*z-y*z+1)
        case ("2143", "3412", "1423"):
            return 4*(1+x)*(1+y)*(1+z)**2*(1+z-x*y)
        case ("2143", "3412", "3142"):
            return 4*(1+x)*(1+y)*(1+z)**2*(1-x*y)
        case ("2143", "3412", "4312"):
            return 4*(1+y)*(1+z)*(x*(x+1)*z-(x+z+1)*(x*y-1))
        case ("1423", "3241", "4312"):
            return 4*(1+x)*(1+y)*(x*y+x+y+z+1)*(x*y+x+y+z+1-x*y*z)
        case ("2143", "1423", "4312"):
            return 4*(1+y)*(1+y+z)*(x*x*z-x*y*z+x*y+x*z+x+y+z+1)
        case ("2143", "4312", "3421"):
            return 4*(1+y)*(1+z)*((x*x+x+1)*(y+z)+x+1-(2*x*x-x-1)*y*z)
        case _:
            return None


def verify_slices():
    indices, directions, pencils, shift, actions = certificate_data()
    mirror = transpose_action(indices, directions, pencils, shift)
    actions = actions + [tuple(mirror[i] for i in action) for action in actions]
    require(len(set(actions)) == 24, "Expected the 24 gap symmetries")
    orbits = tuple(triple_orbits(actions))
    require(len(orbits) == 25 and sum(size for _, size in orbits) == 286,
            "Incorrect triple orbit counts")
    vectors, matrices = block_directions(indices, directions, pencils)

    @lru_cache(maxsize=None)
    def sample(chosen):
        choices = ((0, 1),) + chosen
        vector = [sum(power*vectors[i][j] for i, power in choices) for j in range(14)]
        pencil = [[sum(power*matrices[i][j][k] for i, power in choices) for k in range(14)]
                  for j in range(14)]
        return matching_polynomial_value(vector, pencil, shift)

    require(DEGREE == 9 and Fraction(2*DEGREE, SCALE) < Fraction(1, 16),
            "The grid must stay in the positive reference component")
    grid = tuple(lattice(3, DEGREE))
    falling = falling_factorial_coefficients()
    fac = factorial(DEGREE)
    table = [[falling[j][k]*(fac//factorial(j)) if k <= j else 0
              for j in range(DEGREE+1)] for k in range(DEGREE+1)]
    positive_slices = positive_orbits = 0
    for triple, size in orbits:
        labels = tuple(CONTACTS[i] for i in triple)
        factored = mixed_polynomial(labels, 0, 0, 0) is not None
        values = {}
        for powers in grid:
            chosen = tuple((i+1, k) for i, k in zip(triple, powers) if k)
            value = sample(chosen)
            if factored:
                expected = mixed_polynomial(labels, *(Fraction(2*k, SCALE) for k in powers))
                require(value == SCALE**DEGREE*expected, f"Incorrect factored restriction {labels} at {powers}")
            values[powers] = value
        for axis in range(3):
            values = apply_coefficient_transform(values, axis, lambda k, j: (-1)**(k-j)*comb(k,j), True)
        for axis in range(3):
            values = apply_coefficient_transform(values, axis, lambda k, j: table[k][j], False)
        require(values[0, 0, 0] == 4*SCALE**DEGREE*fac**3, "Incorrect positive constant")
        require((min(values.values()) < 0) == factored, f"Incorrect coefficient signs for {labels}")
        if not factored:
            positive_slices += size
            positive_orbits += 1
    require((positive_slices, positive_orbits) == (234, 18), "Incorrect nonnegative coefficient counts")
    print("Verified 25 three-axis orbits, including the seven factored restrictions.")
    print("Nonnegative ordinary coefficients on 234 of the 286 slices.")


def det2(entries):
    a, b, c, d = entries
    return a*d-b*c


def null_vector(v, w):
    return v*v+w*w, 2*v*w, v*v-w*w


def lorentz(x, y):
    return x[0]*y[0]-x[1]*y[1]-x[2]*y[2]


def verify_spin_and_pencil():
    entries = [[tuple(spin_entry(i, j)) for j in LABELS] for i in LABELS]
    # Total degree at most eight. The same triangular Newton grid argument
    # applies to these polynomial identities in eight real coordinates.
    for point in lattice(8, 8):
        q, r = point[:4], point[4:]
        a, b, c, d = q
        t, u, v, w = r
        qnorm, rnorm = dot(q, q), dot(r, r)
        spin = [[sum(sign*q[i]*r[j] for i, j, sign in entry) for entry in row]
                for row in entries]

        def minor(rows, columns):
            return det2([spin[i][j] for i in rows for j in columns])

        overlap = sum(x*x*y*y for x, y in zip(q, r))
        require(sum(spin[i][i]**2 for i in LABELS) == 4*overlap, "Incorrect diagonal sum")
        require(spin[0][0] == dot(q, r) and spin[1][1] == a*t+b*u-c*v-d*w,
                "Incorrect diagonal entries")
        require(minor((0, 1), (0, 1)) ==
                (a*a+b*b)*rnorm+(t*t+u*u)*qnorm-qnorm*rnorm, "Incorrect principal minor")
        require(minor((0, 2), (0, 3)) == (-a*b+c*d)*rnorm+(-t*u+v*w)*qnorm,
                "Incorrect minor 13,14")
        require(minor((0, 2), (1, 2)) == (-a*b+c*d)*rnorm+(t*u-v*w)*qnorm,
                "Incorrect minor 13,23")
        crossed = (minor((0, 1), (0, 2))**2 + minor((0, 1), (1, 3))**2
                   - minor((0, 2), (0, 1))**2 - minor((0, 2), (2, 3))**2)
        require(crossed == -8*(qnorm**2*prod(r)+rnorm**2*prod(q)), "Incorrect exceptional cross term")

        left, right = (-a, w, v, b), (u, c, d, -t)
        mixed = det2([i+j for i, j in zip(left, right)])-det2(left)-det2(right)
        discriminant = mixed**2-4*det2(left)*det2(right)
        tau = 2*(prod(q)+prod(r))-overlap
        B = dot(q, r)
        require(discriminant == -2*tau-B*B, "Incorrect tensor discriminant")

        # Each sum is four times the corresponding Walsh average.
        zero, eps, eta, both = [[0]*3 for _ in range(4)]
        for h, first, second in ((1, 0, 3), (-1, 1, 2)):
            for e in (1, -1):
                null = null_vector(left[first]+e*left[second], right[first]+e*right[second])
                for target, sign in zip((zero, eps, eta, both), (1, e, h, e*h)):
                    for i in range(3):
                        target[i] += sign*null[i]
        require(eta[0] == 2*(a*a+b*b+t*t+u*u-c*c-d*d-v*v-w*w) and eta[2] == 2*(qnorm-rnorm),
                "Incorrect eta coordinates")
        require(eps[:2] == [-4*(a*b+t*u-c*d-v*w), 4*B], "Incorrect epsilon coordinates")
        require(lorentz(both, both) == -16*discriminant, "Incorrect discriminant scale")
        require(lorentz(zero, both) == -lorentz(eta, eps), "Incorrect Lorentz identity")

    for a, b, h, x in lattice(4, 4):
        J, K = b*h+x, b*b+2*a*b+2*x
        require(K*(h*h-a*a)-J*J ==
                a*b*(2*h*h-a*b-2*a*a)+x*(2*h*h-2*a*a-2*b*h-x),
                "Incorrect discriminant bound identity")
        p, u, z = null_vector(h, x)
        require(null_vector(a*h+b*x, b*h+a*x) ==
                ((a*a+b*b)*p+2*a*b*u, 2*a*b*p+(a*a+b*b)*u, (a*a-b*b)*z),
                "Incorrect action on null vectors")
    print("Verified the spin minors and the tensor-pencil identities by exact interpolation.")


if __name__ == "__main__":
    verify_nonzero_spectral_quadratic()
    verify_slices()
    verify_spin_and_pencil()
