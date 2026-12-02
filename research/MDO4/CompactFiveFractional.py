"""Verify and render the shared-section certificates for five-axis row 37."""

from argparse import ArgumentParser
from collections import Counter
import json
from math import prod
import re

from CompactChamberStraight import degree, mass
from FiveChamberData import HERE, LABELS, ZERO, coefficients, lean_terms, lean_vector, physical_actions, section_tables
from FiveChamberOrder import branch_indices, prerequisites
from HoldenChambers import chamber_generators, change_coordinates, polynomial
from HoldenFiveCycles import add, multiply, scale
from IsoclinicGlobal import require


NAME = "CompactFiveFractional"


def positive_coefficients(p):
    return p.get(ZERO, 0) > 0 and all(c >= 0 for c in p.values())


def transformed_bounds(p, bounded):
    d = degree(p, 0)
    height = sum(abs(c)*2**(d-e[0] if bounded else e[0]) for e, c in p.items())
    return tuple(degree(p, k) for k in range(5)), height


def branch_certificate(q, factors, combinations, axes, operation, records, actions):
    indices = branch_indices(combinations)
    needed = prerequisites(records, indices)
    sliced = {i: (tuple(records[i][1]), polynomial(records[i][2], len(records[i][1])))
              for i in needed if records[i][0] == "factor"}
    costs = {label: {tuple(action[k] for k in support) for action in actions} for label, support in LABELS.items()}
    g = chamber_generators(records, sliced, axes, operation, costs, lambda _face: True)

    def transform(p):
        return change_coordinates(p, axes, operation)

    def moved(i):
        return transform(g(i)[0]), *g(i)[1:]

    simple, signed, whole = [], [], {ZERO: 1}
    for (raw, multiplicity), combination in zip(factors, combinations, strict=True):
        p = polynomial(raw, 5)
        for _ in range(multiplicity):
            whole = multiply(whole, p)
            if positive_coefficients(p):
                simple.append(transform(p))
            else:
                signed.append((transform(p), combination))
    require(whole == q and len(signed) == 1, "Expected the one signed factor of five-axis row 37")
    f, combination = signed[0]
    multiplier, old, tagged, _ = coefficients(f, combination, moved)
    weights = {i: Counter() for i in indices}
    for p, c, i in tagged:
        weights[i][p] += c
    common = {ZERO: 1}
    for p in simple:
        require(positive_coefficients(p), "The common factors must keep a positive constant in the chart")
        common = multiply(common, p)
    require(multiply(common, f) == transform(q), "The common factors must recover the full chart numerator")
    anchor = old.get(ZERO, 0)
    require(anchor > 0 or any(g(i)[1] and positive_coefficients(weights[i]) for i in indices),
            "The fractional proof needs a strict anchor")
    residual = add(multiply(multiplier, transform(q)), {ZERO: -anchor}, *[
        scale(multiply(common, multiply(weights[i], moved(i)[0])), -1) for i in indices
    ])
    require(residual == add(multiply(common, old), {ZERO: -anchor}) and all(c >= 0 for c in residual.values()),
            "Incorrect computed full-section remainder")
    upper = operation[0] == "upper"
    q_degrees, q_mass = transformed_bounds(q, upper)
    bounds = {i: transformed_bounds(g(i)[0], upper) for i in indices}
    box = tuple(max(degree(multiplier, k)+q_degrees[k],
                    *(degree(common, k)+degree(weights[i], k)+bounds[i][0][k] for i in indices))
                for k in range(5))
    width = (mass(multiplier)*q_mass + mass(common)*sum(mass(weights[i])*bounds[i][1] for i in indices)
             + anchor).bit_length()

    k = 0 if upper else 1
    checker = "Bounded" if upper else "Translated"
    weight_source = "![" + ",\n   ".join(lean_terms(weights[i]) for i in indices) + "]"
    easy_source = "[" + ", ".join(map(lean_terms, simple)) + "]"
    source = f"""private def certificate{k} : Certificate 5 {len(indices)} :=
  ⟨terms 37,
   {lean_terms(multiplier)},
   {weight_source},
   {easy_source},
   {anchor}, {lean_vector(box)}, {width}⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 160000000 in
set_option Elab.async false in
private theorem checked{k} : CompactFiveThreshold.check{checker} 0 tables{k} strict{k} certificate{k} = true := by
  decide +kernel

"""
    return source, prod(d+1 for d in box)*(width+1)


def render():
    source = (HERE / "FiveChamberFractional.lean").read_text(encoding="utf8")
    source = source.replace("import MDO4.FiveChamberUnitInterval", "import MDO4.CompactFiveThreshold", 1)
    source = source.replace("OMA.MDO4.FiveChamberFractional", f"OMA.MDO4.{NAME}")
    source = source.replace("Fractional five-axis certificates rendered by `FiveChamberFractional.py`.",
                            "The fractional seed with a directly checked remainder in each chart.")
    source = source.replace("open FiveChamberCertificate (Certificate constant constant_value)",
                            "open FiveChamberCertificate (constant constant_value)\nopen CompactChamberTable (Certificate)")
    source = source.replace("open FiveChamberGenerators FiveChamberCoordinates FiveChamberUnitInterval",
                            "open FiveChamberGenerators FiveChamberCoordinates")
    axes, table = section_tables(5)[37]
    raw = json.loads((HERE / "HoldenChambers.json").read_text(encoding="utf8"))
    factors, branches = next((f, b) for a, f, b in raw["cases"] if tuple(a) == axes)
    actions = physical_actions()
    widths = []
    for k, (operation, combination) in enumerate(branches):
        generated, width = branch_certificate(table, factors, combination, axes, operation, raw["generators"], actions)
        widths.append(width)
        start = source.index(f"private def certificate{k} :")
        end = source.index("set_option", start)
        source = source[:start] + generated + source[end:]
        function = "bounded" if k == 0 else "translated"
        pattern = rf"  exact {function}_product_pos[^\n]+\n    \(by decide \+kernel\) \(by decide \+kernel\) x hx hbound hg hs"
        source, found = re.subn(pattern,
                               f"  exact CompactFiveThreshold.{function}_pos 0 tables{k} strict{k} certificate{k}\n"
                               f"    checked{k} x hx hbound hg hs", source)
        require(found == 1, "The old chart proof must have one expandable certificate")
    return source, widths


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write the generated Lean file")
    args = parser.parse_args()
    p = HERE / f"{NAME}.lean"
    source, widths = render()
    if args.write:
        p.write_text(source, encoding="utf8", newline="\n")
    else:
        require(p.read_text(encoding="utf8") == source, "The checked-in fractional sign changed")
    print(f"{NAME}: {len(source.encode())} UTF-8 bytes; packed widths {widths}")
