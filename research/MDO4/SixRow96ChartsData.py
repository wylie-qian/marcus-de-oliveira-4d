"""Generate and check compact integer data for the section 96 extrapolators."""

import argparse
from math import comb, prod
from pathlib import Path

from FiveChamberData import lean_terms, lean_vector
from HoldenFiveCycles import add, monomials
from HoldenThreeSingletonCycles import product_substitutions, project_polynomial
from IsoclinicGlobal import require
from SixChamberData import header, load_inputs


def charts():
    one, a, b, c, d, e, f = (monomials("abcdef", var) for var in ("1", "a", "b", "c", "d", "e", "f"))
    small = tuple((i, var, add(one, var)) for i,var in enumerate((a,b,c)))
    large = ((0,add(one,a),one), (1,b,monomials("abcdef","1 a b ab")),
             (2,c,monomials("abcdef","1 a c ac")))
    for raw in (small,large,*(product_substitutions(i) for i in (1,2,3))):
        table = dict((i,(u,v)) for i,u,v in raw)
        yield tuple(table.get(i,(var,one)) for i,var in enumerate((a,b,c,d,e,f)))


def exponent_sum(index):
    return sum(index[3:])


def checked_metrics():
    table = load_inputs()[0][6][96][1]
    denominator_degrees = [max(e[i] for e in table) for i in range(6)]
    require(denominator_degrees == [3,3,3,2,2,2], "Unexpected axis degrees")
    for chart in charts():
        numeric = []
        for k in range(1,6):
            lower = {e:c*(comb(5,k)-comb(exponent_sum(e),k)) for e,c in table.items()}
            c_monomial = (0,0,1,0,0,0)
            lower[c_monomial] -= 1
            # Retain zero-coefficient terms for bounding the Lean expression's degrees.
            projected, d = project_polynomial(lower, [(i,u,v) for i,(u,v) in enumerate(chart)])
            require(d == denominator_degrees and min(projected.values()) > 0,
                    "Extrapolation lower bound failed")
            numeric.append(lower)
        size, degree = 0, [0]*6
        for source in numeric:
            mass = 0
            for exponents, coefficient in source.items():
                factors = [(p,e) for (u,v),i,D in zip(chart, exponents, denominator_degrees, strict=True)
                           for p,e in ((u,i),(v,D-i))]
                mass += abs(coefficient)*prod(sum(map(abs,p.values()))**k for p,k in factors)
                for i in range(6):
                    degree[i] = max(degree[i],sum(k*max(e[i] for e in p) for p,k in factors))
            # The actual syntax represents subtraction of c as a separate one-term table entry.
            parts = [(p,e) for (u,v),i,D in zip(chart,c_monomial,denominator_degrees,strict=True)
                     for p,e in ((u,i),(v,D-i))]
            size = max(size,mass+2*prod(sum(map(abs,p.values()))**k for p,k in parts))
        yield degree,size.bit_length()


def render():
    chart_rows = tuple(charts())
    metrics = tuple(checked_metrics())
    lines = header("SixRow96ChartsData", ["SixRow96Radial"],
                   "Degree bounds and exact substitutions for section 96.", source="SixRow96ChartsData.py")
    lines.extend(["open scoped Matrix", "open SectionPolynomial (Term)", ""])
    for name,k in (("numerator",0),("denominator",1)):
        for j,chart in enumerate(chart_rows):
            lines.append(f"private def {name}{j} : Fin 6 → List (Term 6) := ![")
            lines.append(",\n".join("  "+lean_terms(pair[k]) for pair in chart)+"]")
            lines.append("")
        lines.extend([f"def {name} : Fin 5 → Fin 6 → List (Term 6) := "
                      +lean_vector(f"{name}{j}" for j in range(5)), ""])
    lines.extend(["def box : Fin 5 → Fin 6 → ℕ := " + lean_vector(lean_vector(d) for d,_ in metrics), "",
                  "def bits : Fin 5 → ℕ := " + lean_vector(n for _,n in metrics), "",
                  "end OMA.MDO4.SixRow96ChartsData", ""])
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    args.destination.write_text(render(), encoding="utf8", newline="\n")
