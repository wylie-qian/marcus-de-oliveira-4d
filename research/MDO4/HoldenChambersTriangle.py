"""Verify the simple-root test on the principal and two-singleton triangle slice."""

from collections import defaultdict
from fractions import Fraction

from HoldenChambers import change_coordinates
from HoldenFiveCycles import add, divide_exact, evaluate, monomials, multiply, scale
from HoldenTangent import section, verify_reference
from HoldenTriples import block_directions, transpose_action
from IsoclinicGlobal import CONTACTS, require
from IsoclinicGlobalClassical import SCALE, certificate_data


AXES = (0, 3, 4, 7, 9, 12)
BASE = (0, 3, 4, 9)


def product(*polynomials):
    result = polynomials[0]
    for factor in polynomials[1:]:
        result = multiply(result, factor)
    return result


def dominates(target, *terms):
    remainder = add(target, *[scale(term, -1) for term in terms])
    require(all(value > 0 for value in remainder.values()), "Unexpected negative residual")


def verify_coefficients(q):
    rows = defaultdict(dict)
    for (a, b, c, d, e, f), value in q.items():
        rows[d, f][a, b, c, e] = value
    require(set(rows) == {(i, j) for i in range(3) for j in range(3)},
            "Expected a biquadratic in the two outer crossed coefficients")
    require(all(rows[j,i] == {(a,c,b,e): v for (a,b,c,e),v in row.items()}
                for (i,j),row in rows.items()), "Expected reflection exchanging the outer pairs")

    def m(words):
        return monomials("abce", words)

    def square(left, right, multiplier=1):
        root = add(m(left), scale(m(right), -multiplier))
        return multiply(root, root)

    j = add(m("b c e"), scale(m("abe ace"), -1))
    dc = add(m("c e"), scale(m("ace"), -1))
    cc = add(m("1 b c e bc"), scale(m("bce"), -1))
    tb = add(cc, m("a ab"), scale(m("abe"), -1))
    tc = add(cc, m("a ac"), scale(m("ace"), -1))
    triangle = add(m("aa bb cc"), scale(m("ab ac bc"), -2))
    leading = add(m("1 a b c ab ac bc"), multiply(m("e"), triangle))
    require(rows[2,2] == leading, "Incorrect leading coefficient")

    mixed = divide_exact(rows[0,0], product(m("1 b"), m("1 c")))
    mixed_formula = add(product(m("1 b c e bc"), tb), product(m("a"),
        add(product(m("c ae"), cc),
            product(m("e"), add(m("bc b 1 e bce"), scale(m("cc ce"), -1))))))
    require(mixed == mixed_formula, "Incorrect constant term of the radial polynomial")
    dominates(rows[0,1], product(m("ce"), dc), product(m("bce"), tb),
              scale(product(m("1 b"), mixed), 2))

    def change(poly, chamber):
        return change_coordinates(poly, BASE, (chamber, 9, 1))

    dominates(change(rows[0,2], "upper"))
    dominates(change(rows[0,2], "lower"),
              product(m("bb be"), change(tb, "lower")),
              scale(product(m("b"), change(tb, "lower")), 2),
              product(add(scale(m("e"), Fraction(1, 2)), scale(m("ee"), Fraction(1, 4))),
                      square("c", "a", 2)))

    # Each entry specifies a generator, a monomial multiplier, and its rational weight.
    diagonal_certificate = (
        (dc, "ce", 3, 4), (j, "ce", 1, 4), (j, "be", 1, 1), (j, "bc", 33, 40),
        (tc, "bc", 11, 10), (square("a", "b", 2), "ee", 7, 48),
        (square("a", "b", 2), "be", 7, 16), (square("b", "a", 2), "ee", 7, 24),
        (square("b", "a", 2), "ce", 1, 4), (square("b", "a", 2), "be", 1, 4),
        (square("b", "a", 2), "bce", 77, 160), (square("a", "c", 2), "ee", 7, 16),
        (square("a", "c", 2), "ce", 7, 16), (square("c", "a", 2), "ce", 1, 4),
        (square("c", "a", 2), "be", 1, 4), (square("c", "a", 2), "bce", 33, 160),
        (square("b", "c", 2), "ee", 1, 48), (square("b", "c", 2), "bce", 181, 480),
        (square("c", "b", 2), "ee", 1, 6), (square("c", "b", 2), "bce", 137, 480),
        (mixed, "1", 5, 4),
    )
    dominates(rows[1,1], *[scale(product(m(word), generator), Fraction(p, q))
                            for generator,word,p,q in diagonal_certificate])
    dominates(rows[1,2], multiply(m("b"), tb),
              scale(multiply(m("e"), square("a", "c", 2)), Fraction(1, 4)),
              multiply(m("1 b e"), leading))
    return j, tb, tc, leading


def verify_zero_height(q):
    # Substitute a=((1+d)(1+f)+e(1+d+f))/e and clear e^2.
    require(max(p[0] for p in q) == 2, "Incorrect power of the principal coefficient")
    height = monomials("abcdef", "1 d f df e de ef")
    powers = ({(0,)*6: 1}, height, multiply(height, height))
    projected = add(*[multiply({(0,b,c,d,e+2-a,f): v}, powers[a])
                      for (a,b,c,d,e,f),v in q.items()])
    for axis in (3, 4):
        projected = change_coordinates(projected, AXES, ("upper", axis, 1))
    require(all(value > 0 for value in projected.values()) and
            projected.get((0,0,0,0,1,0),0) > 0,
            "The candidate root must avoid zero height")


def verify():
    indices, vectors, pencils, shift, actions = certificate_data()
    require(tuple(CONTACTS[i] for i in AXES) ==
            ("2143", "1423", "3241", "3142", "4312", "4123"), "Incorrect contact labels")
    mirror = transpose_action(indices, vectors, pencils, shift)
    actions = actions + [tuple(mirror[i] for i in action) for action in actions]
    require(any(tuple(action[i] for i in AXES) == (0,4,3,12,9,7) for action in actions),
            "The full slice must be reflection symmetric")
    require(any(tuple(action[i] for i in (0,3,9)) == (0,4,9) for action in actions),
            "Expected both compatible singleton bounds")
    vectors, pencils = block_directions(indices, vectors, pencils)
    positions = (0, *(i+1 for i in AXES))
    local_pencils = [pencils[i] for i in positions]
    k, p, q = section([vectors[i] for i in positions], local_pencils, shift)
    expected_k = add(monomials("abcdef", "1 d e f de df ef"),
                     scale(monomials("abcdef", "ae"), -1))
    require(k == expected_k, "Incorrect height polynomial")
    j, tb, tc, leading = verify_coefficients(q)
    verify_zero_height(q)
    scales = [SCALE]+[2]*6
    require(all(value % divisor == 0 for matrix,divisor in zip(local_pencils,scales)
                for row in matrix for value in row), "Expected integral unit pencils")
    local_pencils = [[[value//divisor for value in row] for row in matrix]
                     for matrix,divisor in zip(local_pencils,scales)]
    point = (Fraction(1, 2),)*3 + (8, 361, 8)
    base = point[:3]+point[4:5]
    require(all(evaluate(poly,base) > 0 for poly in (j,tb,tc)) and evaluate(leading,base) < 0,
            "The reference must belong to the connected branch")
    verify_reference(local_pencils, shift, k, p, q, point)
    print("Verified the biquadratic coefficients, nonzero height, and reference Hessian.")
    return AXES


if __name__ == "__main__":
    verify()
