"""Check the scaled six-axis certificate with two principal and two singleton axes."""

from collections import Counter
from fractions import Fraction
import json
from math import comb, factorial
from pathlib import Path

from HoldenFiveCycles import add, combine, combined_pencil, divide_exact, monomials, multiply, scale
from HoldenTriples import block_directions
from IsoclinicGlobal import CONTACTS, require
from IsoclinicGlobalClassical import (
    DEGREE, SCALE, apply_coefficient_transform, certificate_data, falling_factorial_coefficients,
    lattice, matching_polynomial_value,
)


AXES = (0, 1, 3, 4, 9, 10)


def restriction():
    """Return Q/4 in the ordinary block coefficients on this support."""
    require(DEGREE == 9 and Fraction(2*DEGREE, SCALE) < Fraction(1,16),
            "The interpolation grid must stay in the positive reference component")
    require(tuple(CONTACTS[i] for i in AXES) == ("2143","3412","1423","3241","4312","3421"),
            "Incorrect six-axis labels")
    indices, directions, pencils, shift, actions = certificate_data()
    require(any(tuple(action[i] for i in AXES) == (0,1,4,3,9,10) for action in actions),
            "The singleton exchange must preserve the other four axes")
    vectors, matrices = block_directions(indices, directions, pencils)
    take = (0, *(i+1 for i in AXES))
    vectors = [vectors[i] for i in take]
    matrices = [matrices[i] for i in take]
    samples = {point: matching_polynomial_value(combine(vectors,point), combined_pencil(matrices,point), shift)
               for point in lattice(6, DEGREE)}
    require(len(samples) == 5005, "Incorrect six-axis interpolation grid size")
    falling = falling_factorial_coefficients()
    fac = factorial(DEGREE)
    for axis in range(6):
        samples = apply_coefficient_transform(samples,axis,lambda k,j: (-1)**(k-j)*comb(k,j),True)
    for axis in range(6):
        samples = apply_coefficient_transform(
            samples,axis,lambda k,j: falling[j][k]*(fac//factorial(j)),False,
        )
    result = {}
    for powers, value in samples.items():
        if value:
            numerator = value*(SCALE//2)**sum(powers)
            coefficient, remainder = divmod(numerator,4*SCALE**DEGREE*fac**6)
            require(remainder == 0, "Expected an integer coefficient of Q/4")
            result[powers] = coefficient
    require(result[0,0,0,0,0,0] == 1, "Incorrect six-axis constant")
    return result


def scaled_coefficients(polynomial):
    """Expand a times the stripped polynomial divided by u at u=t/(1+t)."""
    require(max(j-i for i,j,*_ in polynomial) == 1, "Incorrect clearing power of a")
    numerator = Counter()
    for (i,j,*tail), value in polynomial.items():
        powers = (1+i-j,*tail)
        for k in range(j+1):
            numerator[powers,sum(tail)+k] += value*(-1)**k*comb(j,k)
    require(all(power or not value for (_,power),value in numerator.items()),
            "The numerator must be divisible by u")
    degree = max(power-1 for (_,power), value in numerator.items() if value)
    coefficients = [Counter() for _ in range(degree+1)]
    for (powers,power), value in numerator.items():
        if value:
            for j in range(power-1,degree+1):
                coefficients[j][powers] += comb(degree+1-power,j+1-power)*value
    return coefficients


def proper_factor(polynomial, axes, factors):
    selected = set(axes)
    projection = {tuple(p[i] for i in (0,2,3,4,5)): value for p,value in polynomial.items()
                  if all(not k or axis in selected for axis,k in zip(AXES,p))}
    for divisor in factors:
        projection = divide_exact(projection,monomials("acdfg",divisor))
    require(projection[0,0,0,0,0] == 1, "Incorrect proper-factor normalization")
    return projection


def generators(polynomial, stripped):
    def monomial(word):
        return monomials("acdfg",word)

    a, c, d, f, g, one = (monomial(s) for s in ("a","c","d","f","g","1"))
    K = monomial("1 a aa")
    multiple = monomial("1 a")
    negative = add(multiple,scale(monomial("aa"),-2))
    result = {"J2": add(c,d,f,scale(monomial("acf adf"),-1))}
    for i, H in enumerate((g,add(g,c),add(g,d),add(g,c,d))):
        product = multiply(f,H)
        result[f"delta{i}"] = add(multiply(add(one,f),add(one,H)),multiply(a,add(one,scale(product,-1))))
        result[f"C{i}"] = add(multiply(K,add(f,H)),multiple,multiply(negative,product))
    for i, (C,D) in enumerate(((add(c,a),d),(c,add(d,a))),1):
        result[f"T{i}"] = add(multiply(add(one,C),add(one,D)),multiply(f,add(one,scale(multiply(C,D),-1))))

    for name, first, second in (("1-a",one,a),("a-d",a,d),("c-d",c,d)):
        difference = add(first,scale(second,-1))
        result[name] = multiply(difference,difference)
    for name, axes, factors in (
        ("axis-0-3-9-2", (0,3,9), ("1 c","1 c f")),
        ("axis-0-3-9-10-2", (0,3,9,10), ("1 c","1 g")),
        ("axis-0-4-9-10-2", (0,4,9,10), ("1 d","1 g")),
        ("axis-0-3-4-9-2", (0,3,4,9), ("1 c","1 d")),
        ("axis-0-3-4-9-10-3", (0,3,4,9,10), ("1 c","1 d","1 g")),
    ):
        result[name] = proper_factor(polynomial,axes,factors)
    for omitted in (2,3):
        smaller = {p: value for p,value in stripped.items() if not p[omitted]}
        rows = scaled_coefficients(smaller)
        require(len(rows) == 5, "Incorrect scaled degree of a singleton deletion")
        for j, row in enumerate(rows):
            result[f"five-{omitted}-{j}"] = row
    return result


def verify():
    polynomial = restriction()
    stripped = divide_exact(polynomial,monomials("abcdfg","1 g"))
    rows = scaled_coefficients(stripped)
    require(len(rows) == 8, "Incorrect scaled degree of the six-axis restriction")
    require(min(rows[0].values()) >= 0 and rows[0][0,0,0,0,0] == 1,
            "The lowest coefficient must have strictly positive constant")
    source = json.loads(Path(__file__).with_name("six-two-singletons.json").read_text())
    require(len(source) == 6, "Expected certificates for the six middle coefficients")
    available = generators(polynomial,stripped)
    for j, data in enumerate(source,1):
        remainder = dict(rows[j])
        for name, powers, weight in data:
            weight = Fraction(weight)
            require(name in available and weight > 0 and len(powers) == 5 and all(
                type(k) is int and k >= 0 for k in powers
            ), "Incorrect certificate term")
            term = multiply({tuple(powers): weight},available[name])
            remainder = add(remainder,scale(term,-1))
        require(all(v >= 0 for v in remainder.values()), f"Negative coefficient in scaled term {j}")
    print("Verified the two-singleton six-axis restriction and all six middle coefficient certificates.")


if __name__ == "__main__":
    verify()
