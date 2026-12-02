"""Check the two-region DCF/DFF certificate for six-axis row 41."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
import json

from FiveChamberData import HERE
from HoldenDFFChambers import clear_denominators
from HoldenFiveCycles import add, monomials, multiply, scale
from IsoclinicGlobal import require
from SixChamberData import load_inputs
from SixProjectedDFF import generators, projection


ROW = 41
AXES = (0, 1, 3, 9, 10, 11)


def check_cone(target, sources, weights):
    remainder = Counter(target)
    for i, p, a, b in weights:
        require(0 <= i < len(sources) and a > 0 and b > 0, "Invalid cone weight")
        require(len(p) == len(next(iter(target))) and all(j >= 0 for j in p), "Invalid monomial")
        for e, c in sources[i].items():
            remainder[tuple(j+k for j, k in zip(p, e, strict=True))] -= Fraction(a*c, b)
    require(min(remainder.values()) >= 0, "A cone identity has a negative remainder")
    return remainder


def words(text):
    return monomials("atcxyz", text)


ONE, A, T, C, F, G, H = (words(word) for word in ("1", "a", "t", "c", "x", "y", "z"))
DELTA = add(ONE, multiply(A,T))


def product(*polynomials):
    result = ONE
    for p in polynomials:
        result = multiply(result, p)
    return result


def crossed(a, f, g):
    return add(product(add(ONE,f), add(ONE,g)), product(a, add(ONE, scale(multiply(f,g),-1))))


def spectral(a, f, g):
    P = add(ONE, a, multiply(a,a))
    Q = add(ONE, a, scale(multiply(a,a),-2))
    return add(multiply(P,add(f,g)), a, ONE, product(Q,f,g))


def chart(p):
    """Take C=(delta+ell)/t and H=delta*C/(ell*(1+rho))."""
    factors = {"a": A, "t": T, "ell": C, "f": F, "g": G, "omega": add(ONE,H),
               "delta": DELTA, "C": add(DELTA,C)}
    powers = [{"a":1}, {"t":1}, {"C":1,"t":-1}, {"f":1}, {"g":1},
              {"delta":1,"C":1,"t":-1,"ell":-1,"omega":-1}]
    return clear_denominators(p, factors, powers)


def budget_polynomials():
    # Here the singleton coefficient is the distinguished variable in CFF.
    shifted_second = add(product(add(ONE,H), add(product(DELTA,add(ONE,F)),T)),
                         product(C, add(product(DELTA,add(ONE,scale(product(F,H),-1))),
                                        scale(product(T,H),-1))))
    return [add(C, F, scale(product(A,C,F),-1)), crossed(A,F,G), spectral(A,F,G),
            crossed(A,F,add(G,C)), spectral(A,F,add(G,C)),
            crossed(C,F,H), spectral(C,F,H), crossed(C,F,add(H,A)), spectral(C,F,add(H,A)),
            shifted_second]


def high_sources():
    differences = (add(p,scale(q,-1)) for p,q in combinations((A,T,C,F,G,H,ONE),2))
    return [*(chart(p) for p in budget_polynomials()), *(multiply(p,p) for p in differences)]


def verify():
    tables = load_inputs()[0]
    axes, target = tables[6][ROW]
    require(axes == AXES, "The double DCF support order changed")
    records = json.loads((HERE / "double-dcf-cap.json").read_text(encoding="utf8"))
    slices = [{e[:-1]: c for e,c in target.items() if e[-1] == k} for k in range(3)]
    require(sum(map(len,slices)) == len(target), "The spectator degree exceeds two")
    require(tables[5][18] == (axes[:-1],slices[0]), "The lower anchor must be row 18")

    cap = add(monomials("atcxy", "1 at"), scale(monomials("atcxy", "tc"),-1))
    require(len(records["low"]) == 2, "Both low-region slopes are required")
    for p, weights in zip(slices[1:], records["low"], strict=True):
        _, _, projected = projection(p)
        check_cone(projected, [*generators(), cap], weights)

    D = max(sum(p[1:]) for p in target)
    powers = [ONE]
    for _ in range(D):
        powers.append(multiply(powers[-1], DELTA))
    projected = add(*(multiply({p:c}, powers[D-sum(p[1:])]) for p,c in target.items()))
    remainder = check_cone(chart(projected), high_sources(), records["high"])
    require(remainder[(0,2,0,0,0,0)] > 0, "The high-region numerator must contain a positive t-squared term")
    print("Verified both low-region slopes and the strictly anchored high-region numerator for row 41.")


if __name__ == "__main__":
    verify()
