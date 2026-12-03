"""Render the seed-free recursive signs as Lean certificates on the genuine budget."""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
import json
from math import lcm
from pathlib import Path
import re

from CompactSupportCover import lean_vectors
from RecursiveSectionSigns import (
    ACTIONS, HERE, SIX_ROWS, Signs, add_scaled, decode_powers, decode_support,
    factor_sections, principal_slack, require, section_tables, to_face,
)
from SectionTree import read_sections


ROWS = (13,15,19,20,23,25,27,30,31,39,51,66,73,99)
NAMES = {3:"Triple",4:"Four",5:"Five",6:"Six"}
SIX_BATCHES = (ROWS[:7], ROWS[7:-1], ROWS[-1:])


def vector(items):
    return "![" + ",".join(map(str,items)) + "]"


def term_code(powers):
    address = 0
    for e in powers:
        require(0 <= e < 4, "The monomial does not fit in base four")
        address = 4*address+e
    return address


def table(terms):
    return "table [" + ",".join(f"({c},{term_code(m)})" for m,c in sorted(terms.items())) + "]"


def ordered(p, physical, native):
    f = tuple(physical.index(i) for i in native)
    return {tuple(m[i] for i in f):c for m,c in p.items()}


def row_sources():
    triple = lean_vectors("TripleSectionData.lean","private def axisOrder","private theorem",3)
    families = read_sections()
    rows = {3:triple, **{d:[a for a,_ in fs] for d,fs in families.items()}}
    return {tuple(sorted(a)):(j,a) for bs in rows.values() for j,a in enumerate(bs)}


def cone_terms(step):
    if step == 0 or step[0] == 1:
        return []
    if step[0] == 2:
        return [(step[1],0,1,1)]
    require(step[0] == 3, "Unknown original-coordinate proof")
    return [(w+[1,1])[:4] for w in step[1]]


def donor_reference(word):
    face_mask,exponents = divmod(-1-word,4**9)
    face = decode_support(face_mask)
    ref,image = to_face(face)
    return ref,image,exponents


def dependency_closure(targets, rules):
    remaining = list(targets)
    known = set()
    while remaining:
        a = remaining.pop()
        if a not in known:
            known.add(a)
            remaining.extend(rules[a])
    return known


class Program:
    def __init__(self):
        source = json.loads((HERE/"recursive-section-signs.json").read_text(encoding="ascii"))
        splits = {decode_support(mask):{decode_powers(k,mask.bit_count(),4):c for k,c in p}
                  for mask,p in source["splits"]}
        self.sections = section_tables()
        self.factors = factor_sections(self.sections,splits)
        self.checker = Signs(self.factors,source["products"])
        self.rows = row_sources()
        self.proofs = {decode_support(mask):p for mask,p in source["recursive"]}
        self.rules = dict(self.checker.row(mask,p) for mask,p in source["recursive"])
        self.by_id = {j:a for a,j in SIX_ROWS.items()}

    def context(self, targets):
        faces = dependency_closure(targets,self.rules)
        references = defaultdict(set)
        for a in faces:
            for f in self.proofs[a]:
                for g,_,_,_ in cone_terms(f):
                    if g < 0:
                        ref,_,choice = donor_reference(g)
                        references[ref].add(choice)
        return sorted(faces,key=lambda a:(len(a),a)), references

    def names(self, axes):
        j,native = self.rows[axes]
        module = NAMES[len(axes)]+"SectionData"
        return f"{len(axes)}_{j}",native,f"({module}.axes {j})",f"({module}.terms {j})"

    def donor_name(self, ref, choice):
        label,_,_,_ = self.names(ref)
        return f"donor{label}_{choice}"

    def easy(self, step, p, axes, native):
        if step == 0:
            return ".coefficients"
        require(step[0] == 1, "Unexpected guarded prefix")
        a = step[1]
        others = [b for b in native if b != a and b < 3]
        require(len(others) == 1, "The batch requires a two-axis principal rule")
        j = axes.index(others[0])
        for d in range(max(m[j] for m in p),10):
            h = principal_slack(p,axes,a,d)
            if min(h.values()) >= 0 and h[(0,)*len(axes)+(d,)] > 0:
                return f".principal {native.index(a)} {native.index(others[0])} {d}"
        raise ValueError(f"No principal certificate for {axes}")

    def spec(self, a, native, g):
        if g < 0:
            ref,image,choice = donor_reference(g)
            label,order,axes,_ = self.names(ref)
            action = next(r for r,act in enumerate(ACTIONS) if tuple(act[i] for i in ref) == image)
            mapping = vector(native.index(ACTIONS[action][i]) for i in order)
            d = self.donor_name(ref,choice)
            return f".lift {action} {mapping} ⟨{axes},{d}⟩",d+"_pos"
        name,rem = divmod(g,16**3)
        x,y,z = rem//256, (rem//16)%16, rem%16
        if name == 0:
            i,j = native.index(x),native.index(y)
            return (f".slack {i} {j}" if z == 15 else f".star {i} {j} {native.index(z)}"),None
        require(name in (1,2,3), "Unexpected cost in the seed-free batch")
        for r,act in enumerate(ACTIONS):
            i,j,k = (act[l] for l in Signs.labels[name-1])
            if i == x and {j,k} == {y,z}:
                f = vector(native.index(i) for i in (i,j,k))
                return f".{('dcf','dff','ccf')[name-1]} {r} {f}",None
        raise ValueError(f"Missing physical relabeling for {a}")

    def render_row(self, axes, counted_donors=()):
        label,native,ax,q = self.names(axes)
        size = len(axes)
        factors = self.factors[axes]
        steps = self.proofs[axes]
        require(len(factors) == len(steps) and factors[-1][1] == 1, "Invalid residual multiplicity")
        prefix = []
        for (f,n),step in zip(factors[:-1],steps[:-1]):
            arg = f"repeated {n} ({table(ordered(f,axes,native))})"
            if step != 0:
                arg += f" ({self.easy(step,f,axes,native)})"
            prefix.append(arg)
        p = f"prefix{label}"
        t = f"tail{label}"
        lines = [f"private def {p} : Prefix {size} :=", "  " + (" ++\n  ".join(prefix) if prefix else "[]"),""]
        weights = cone_terms(steps[-1])
        full_section = bool(weights) and all(step == 0 for step in steps[:-1])
        givens = []
        if weights:
            denominator = lcm(*(d for _,_,_,d in weights))
            remainder = factors[-1][0].copy()
            encoded = defaultdict(dict)
            for g,m,n,d in weights:
                powers = decode_powers(m,size,4)
                guard = self.checker.generator(axes,g)[0]
                factor = Fraction(n,d)
                add_scaled(remainder,guard,-factor,powers)
                scale = int(factor*denominator)
                encoded[g][powers] = encoded[g].get(powers,0)+scale
            require(all(c >= 0 for c in remainder.values()), "Invalid reconstructed coefficient remainder")
            anchor = int(remainder.get((0,)*size,0)>0)
            guards = []
            weight_lists = []
            for g,v in encoded.items():
                spec,proof = self.spec(axes,native,g)
                guards.append(spec)
                w = f"({table(ordered(v,axes,native))})"
                weight_lists.append(f"(weightProduct {p} {w})" if full_section else w)
                givens.append("trivial" if proof is None else "exact "+proof)
            lines.extend((f"private def {t} : Tail {size} :=",
                          f"  .cone {vector(guards)}",
                          f"    ⟨{denominator},{vector(weight_lists)},{anchor}⟩",""))
        else:
            e = self.easy(steps[-1],factors[-1][0],axes,native)
            lines.extend((f"private def {t} : Tail {size} := .simple ({e})",""))
        assumptions = ["(by", "    intro i", "    fin_cases i", *("    · "+g for g in givens)]
        lines.append(f"theorem row{label}_pos : PositiveOnBudget {ax} {q} :=")
        invocation = (f"  Tail.positive {ax} {q} {t} (by decide +kernel)" if full_section
                      else f"  positive {ax} {q} {p} {t} (by decide +kernel)")
        if givens:
            lines.append(invocation+" "+assumptions[0])
            lines.extend(assumptions[1:-1]+[assumptions[-1]+")",""])
        else:
            lines.extend((invocation+" trivial",""))
        for choice in sorted(counted_donors):
            chosen = []
            i = 0
            for (_,n),k in zip(factors,decode_powers(choice,len(factors),4)):
                require(0 <= k <= n,"A donor requests too many copies of a factor")
                chosen.extend(range(i,i+k))
                i += n
            ids = "[" + ",".join(map(str,chosen)) + "]"
            d = self.donor_name(axes,choice)
            lines.extend((f"def {d} : List (Term {size}) := donor {q} {p} {ids}",
                          f"theorem {d}_pos : PositiveOnBudget {ax} {d} :=",
                          f"  donor_pos {ax} {q} {p} {ids} row{label}_pos (by decide +kernel) (by decide +kernel)",""))
        return lines


def header(imports, desc):
    return [*("import MDO4."+name for name in imports), "", f"/-! {desc} -/", "",
            "namespace OMA.MDO4.RecursiveSixSigns", "",
            "open RecursiveSectionProgram", "open SectionPolynomial (Term)",
            "open SectionFactorBudget (PositiveOnBudget)", "",
            "set_option Elab.async false", "set_option maxRecDepth 80000", "set_option maxHeartbeats 0", ""]


def footer():
    return ["end OMA.MDO4.RecursiveSixSigns", ""]


def render(rows=ROWS, batches=SIX_BATCHES):
    program = Program()
    all_axes, refs = program.context({program.by_id[j] for j in rows})
    lower = header(("RecursiveSectionProgram","TripleSectionData","FourSectionData","FiveSectionData"),
                   "Seed-free proper-face signs from the finite recursive sign book.")
    for axes in all_axes:
        if len(axes)<6:
            lower += program.render_row(axes,refs[axes])
    output = {"RecursiveSectionLower":"\n".join(lower+footer())}
    batch_names = []
    for k,group in enumerate(batches):
        name = f"RecursiveSixSigns{k}"
        batch_names.append(name)
        block = header(("RecursiveSectionLower","SixSectionData"),
                       "Six-axis signs with computed factors and sparse nonnegative remainders.")
        for j in group:
            block += program.render_row(program.by_id[j])
        output[name] = "\n".join(block+footer())
    entry = header(batch_names,"The seed-free recursive signs used by the ordinary dispatcher.")
    entry += ["def cases : Finset (Fin 103) := {"+",".join(map(str,rows))+"}", "",
              "theorem evaluate_pos (j : Fin 103) (hj : j ∈ cases) :",
              "    PositiveOnBudget (SixSectionData.axes j) (SixSectionData.terms j) := by",
              "  simp only [cases, Finset.mem_insert, Finset.mem_singleton] at hj",
              "  rcases hj with " + " | ".join("rfl" for _ in rows),
              *(f"  · exact row6_{j}_pos" for j in rows), ""]
    output["RecursiveSixSigns"] = "\n".join(entry+footer())
    return output


def replace_dispatcher(source, selected=ROWS):
    """Rewire the selected branches without changing the public ordinary case set."""
    marker = re.compile(r"(?m)^private def group\d+ : Finset \(Fin 103\) := \{([^}]*)\}")
    matches = list(marker.finditer(source))
    require(matches, "The ordinary dispatcher has no groups")
    choose = set(selected)
    used = set()
    end = source.index("\ndef cases : Finset (Fin 103)")
    for m in reversed(matches):
        group = [int(i) for i in m[1].split(",")]
        body = source[m.start():end]
        proof = list(re.finditer(r"(?m)^  · exact .+$",body))
        require(len(proof) == len(group),"The ordinary branch list does not match its case set")
        for j,site in reversed(list(zip(group,proof))):
            if j in choose:
                require(j not in used,"Repeated ordinary row")
                used.add(j)
                body = body[:site.start()]+f"  · exact RecursiveSixSigns.row6_{j}_pos"+body[site.end():]
        source = source[:m.start()]+body+source[end:]
        end = m.start()
    require(used == choose,"Missing ordinary branches")
    new_import = "import MDO4.RecursiveSixSigns\n"
    if new_import not in source:
        source = new_import+source
    return source


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path,help="write the checked Lean sources to this directory")
    parser.add_argument("--check",action="store_true",help="verify existing sources without changing them")
    parser.add_argument("--dispatcher",type=Path,help="also render the selected branch replacements in this dispatcher")
    args = parser.parse_args()
    sources = render()
    if args.dispatcher is not None:
        sources["RectangleRemainderSigns"] = replace_dispatcher(args.dispatcher.read_text(encoding="utf8"))
    if not args.check:
        args.output.mkdir(parents=True,exist_ok=True)
    for module,text in sources.items():
        path = args.output/(module+".lean")
        if args.check:
            require(path.read_text(encoding="utf8") == text,f"Source differs for {module}")
        else:
            path.write_text(text,encoding="utf8",newline="\n")
    print(f"{len(ROWS)} ordinary rows, {sum(len(s.encode('utf8')) for s in sources.values()):,} generated source bytes.")


if __name__ == "__main__":
    main()
