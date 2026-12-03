"""Check and render an acyclic reuse of six-axis signs on their five-axis faces."""

from argparse import ArgumentParser

from FiveChamberData import HERE, lean_vector
from IsoclinicGlobal import require
from SixChamberData import header, load_inputs


SOURCE = "CompactFiveReuse.py"
GROUPS = (
    {0: 0, 1: 4, 2: 4, 4: 7, 14: 35, 20: 35, 25: 35, 30: 54, 33: 54, 44: 54, 53: 35, 67: 54},
    {12: 14, 19: 41, 23: 37, 26: 41, 43: 57, 51: 41, 56: 37},
    {52: 62, 59: 43, 62: 84, 68: 91, 70: 62},
)
PROVIDERS = {
    0: ("SixPrincipalRow0", "evaluate_pos", ()),
    4: ("SixPrincipalDFFCap", "evaluate_pos", ()),
    7: ("SixPrincipalRow7", "evaluate_pos", ()),
    14: ("CompactChamberProjected0", "row14_pos_of_lower", (7,)),
    35: ("SixHarmonicPair", "evaluate_pos", ()),
    37: ("CompactChamberDFF37", "evaluate_pos_of_lower", (18,)),
    41: ("CompactChamberDFF41", "evaluate_pos_of_lower", (18,)),
    43: ("CompactCheckedStraight1", "row43_pos_of_lower", (23,)),
    54: ("CompactProductCrossed54", "row54_pos", ()),
    57: ("CompactProductDisjoint57", "row57_pos_of_lower", (31, 37)),
    62: ("CompactChamberProjected2", "row62_pos_of_lower", (33,)),
    84: ("CompactCheckedStraight2", "row84_pos_of_lower", (51,)),
    91: ("CompactCheckedStraight3", "row91_pos_of_lower", (67,)),
}


def projections(tables, actions):
    matches = [[] for _ in range(73)]
    by_support = {frozenset(a): (j, a, p) for j, (a, p) in enumerate(tables[5])}
    for upper, (a, q) in enumerate(tables[6]):
        for drop in range(6):
            keep = [i for i in range(6) if i != drop]
            for r, action in enumerate(actions):
                relabel = [action[a[i]] for i in keep]
                row = by_support.get(frozenset(relabel))
                if row is None:
                    continue
                lower, b, p = row
                order = tuple(relabel.index(s) for s in b)
                mapped = tuple(keep[k] for k in order)
                face = {tuple(e[i] for i in mapped): c for e, c in q.items() if e[drop] == 0}
                require(p == face, f"Incorrect zero-coordinate restriction from row {upper} to row {lower}")
                matches[lower].append((upper, drop, r, order))
    require(all(matches), "The six-axis sections must include all five-axis faces")
    return matches


def render_group(group, chosen, faces, previous):
    name = f"CompactFiveReuse{group}"
    used = sorted(set(chosen.values()))
    imports = ["CompactFiveProjection", "CompactFiveBase", *(f"CompactFiveReuse{k}" for k in range(group)),
               *dict.fromkeys(PROVIDERS[u][0] for u in used)]
    lines = header(name, imports, "Strict five-axis signs from verified zero-coordinate faces.", source=SOURCE)
    lines.extend(["open scoped Matrix", "open CompactFiveBase (Sign)",
                  "open SectionFactorBudget (PositiveOnBudget)", "",
                  "set_option Elab.async false", "set_option maxRecDepth 80000",
                  "set_option maxHeartbeats 160000000", ""])
    for upper in used:
        module, proof, dependencies = PROVIDERS[upper]
        args = []
        for k in dependencies:
            if k in previous:
                args.append(f"CompactFiveReuse{previous[k]}.row{k}_pos")
            elif k == 37:
                args.append("CompactFiveBase.seed37")
            else:
                require(all(k not in rows for rows in GROUPS), f"Premature use of five-axis row {k}")
                args.append(f"(CompactFiveBase.evaluate_pos {k} (by decide +kernel))")
        application = " ".join([f"{module}.{proof}", *args])
        lines.extend([f"private theorem high{upper} : PositiveOnBudget (SixSectionData.axes {upper})",
                      f"    (SixSectionData.terms {upper}) :=", f"  {application}", ""])
    for lower, upper in chosen.items():
        _, drop, r, order = next(w for w in faces[lower] if w[0] == upper)
        if order == tuple(range(5)):
            perm = "(Equiv.refl _)"
        else:
            perm = f"order{lower}"
            inverse = tuple(order.index(k) for k in range(5))
            lines.extend([f"private def {perm} : Equiv.Perm (Fin 5) :=",
                          f"  ⟨{lean_vector(order)}, {lean_vector(inverse)}, by decide +kernel, by decide +kernel⟩", ""])
        lines.extend([f"theorem row{lower}_pos : Sign {lower} :=",
                      f"  CompactFiveProjection.positive_face 3 {drop} {perm} {r}",
                      f"    (SixSectionData.axes {upper}) (FiveSectionData.axes {lower}) (by decide +kernel)",
                      f"    (SixSectionData.terms {upper}) (FiveSectionData.terms {lower}) (by decide +kernel) high{upper}", ""])
    return name, "\n".join([*lines, f"end OMA.MDO4.{name}", ""])


def render_lookup(previous):
    name = "CompactFiveSigns"
    lines = header(name, [f"CompactFiveReuse{k}" for k in range(len(GROUPS))],
                   "All five-axis signs using one fractional seed and verified six-axis faces.", source=SOURCE)
    low_rows = sorted([*previous, 37])
    labels = ", ".join(map(str, low_rows))
    lines.extend([
        "open CompactFiveBase (Sign)", "",
        f"private def extra : Finset (Fin 73) := {{{labels}}}", "",
        "private theorem cover (j : Fin 73) : j ∈ CompactFiveBase.cases ∨ j ∈ extra := by",
        "  revert j", "  decide +kernel", "",
        "/-- Strict positivity under the genuine budget for every residual five-axis row. -/",
        "theorem evaluate_pos (j : Fin 73) : Sign j := by",
        "  rcases cover j with h | h", "  · exact CompactFiveBase.evaluate_pos j h",
        "  simp only [extra, Finset.mem_insert, Finset.mem_singleton] at h",
        "  rcases h with " + " | ".join("rfl" for _ in low_rows),
    ])
    for k in low_rows:
        proof = "CompactFiveBase.seed37" if k == 37 else f"CompactFiveReuse{previous[k]}.row{k}_pos"
        lines.append(f"  · exact {proof}")
    lines.extend([
        "", "/-- The set used by the earlier restricted five-axis dispatch. -/",
        "def signCases : Finset (Fin 73) := CompactFiveBase.cases ∪ {0, 1, 2, 4, 12, 23, 26, 30, 52, 59, 62, 67, 68, 70}",
        "", "def orderCases : Finset (Fin 73) := {19, 43, 44}", "",
        "theorem evaluate_sign_case (j : Fin 73) (_ : j ∈ signCases) : Sign j := evaluate_pos j", "",
        "theorem evaluate_order_case (j : Fin 73) (_ : j ∈ orderCases) : Sign j := evaluate_pos j", "",
        f"end OMA.MDO4.{name}", "",
    ])
    return name, "\n".join(lines)


def generated_modules():
    tables, actions, *_ = load_inputs()
    faces = projections(tables, actions)
    previous = {}
    for i, group in enumerate(GROUPS):
        yield render_group(i, group, faces, previous)
        previous.update({j: i for j in group})
    require(len(previous) == 24, "Expected 24 transferred signs and one additional seed")
    yield render_lookup(previous)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write the generated Lean files")
    args = parser.parse_args()
    for name, source in generated_modules():
        path = HERE / f"{name}.lean"
        if args.write:
            path.write_text(source, encoding="utf8", newline="\n")
        else:
            require(path.read_text(encoding="utf8") == source, f"Generated five-axis module differed: {name}")
        print(f"{name}: {len(source.encode())} UTF-8 bytes")
