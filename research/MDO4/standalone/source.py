"""Recover ordinary Lean declarations reached from the two checked entry proof terms."""
from collections import defaultdict
from functools import lru_cache
import re

from CompactOrdinarySource import ASSEMBLY_PREFIX, PUBLIC_ENTRY, replace_sign_calls, source_stages
from verify import HERE


PARENT = "DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1"
CHILD_MODULE = "OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1"
PARENT_MODULE = "OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1"
DECLARATIONS = (r"(?:(?:private|protected|public|noncomputable|local|scoped)\s+)*"
                r"(?:theorem|lemma|def|abbrev|structure|instance|inductive|example|class)\b")
DECL = re.compile("^" + DECLARATIONS)
COMMAND = re.compile(r"^(?:@\[|" + DECLARATIONS + r"|(?:(?:private|protected|public|noncomputable|local|scoped)\s+)*"
                     r"(?:namespace|section|end|variable|universe|open|set_option|include|omit|import|export|attribute)\b)")
LIMIT = re.compile(r"set_option (maxRecDepth|maxHeartbeats|synthInstance\.maxHeartbeats|synthInstance\.maxSize) (\d+)")

# These private aliases live in a shared namespace. The original module
# names distinguish them until the declarations are emitted into one file.
PRIVATE_ALIASES = {
    "SpectralEliminantContinuity": {"Vec": "ContinuityVec", "Mat": "ContinuityMat"},
    "SixRow96Tail": {"Vec": "TailVec"},
    **{f"RecursiveCatalogSigns{i}": {f"verify{i}": f"verifySigns{i}"} for i in (3,4,5)},
}
SOURCE_TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|«[^»]*»|[\w\'!?]+(?:\.[\w\'!?]+)*')


def restore_private_aliases(module, source):
    renames = PRIVATE_ALIASES.get(module)
    if renames:
        return SOURCE_TOKEN.sub(lambda token: renames.get(token[0], token[0]), source)
    return source


def strip_comments(source):
    out = []
    i = depth = 0
    quote = False
    while i < len(source):
        pair, c = source[i:i+2], source[i]
        if depth:
            if pair == "/-" or pair == "-/":
                depth += 1 if pair == "/-" else -1
                i += 2
            else:
                if c == "\n":
                    out.append(c)
                i += 1
        elif not quote and pair == "/-":
            depth = 1
            out.append(" ")
            i += 2
        elif not quote and pair == "--":
            i = source.find("\n", i)
            if i < 0:
                break
        else:
            out.append(c)
            if quote and c == "\\" and i+1 < len(source):
                i += 1
                out.append(source[i])
            elif c == '"':
                quote = not quote
            i += 1
    return "".join(out)


def commands(source):
    lines = source.splitlines()
    starts = [i for i,line in enumerate(lines) if COMMAND.match(line)]
    for lo, hi in zip(starts, starts[1:]+[len(lines)]):
        while hi > lo and not lines[hi-1].strip():
            hi -= 1
        yield lo+1, hi, "\n".join(lines[lo:hi]).strip()


def spans(records, required):
    result = defaultdict(set)
    for line in records:
        mod, name, limits = line.split("\t")
        required.add(name)
        if limits:
            lo, hi = map(int, limits.split("-"))
            owner = "ChildReduction" if mod.startswith("OMAReductions.") else mod.rsplit(".",1)[-1]
            result[owner].update(range(lo,hi+1))
    return result


def local_instances(module, block):
    if module == "ContactContinuation" and "let R := MvPolynomial (Fin d) K" in block:
        block = block.replace("let _ : Algebra R S := g.toRingHom.toAlgebra",
                              "letI aRS : Algebra R S := g.toRingHom.toAlgebra\n"
                              "  letI : Module R S := @Algebra.toModule R S _ _ aRS")
        block = block.replace("have : Module.Finite R S := RingHom.finite_algebraMap",
                              "letI : Module.Finite R S := RingHom.finite_algebraMap")
        block = block.replace("have : FaithfulSMul R S :=", "letI : FaithfulSMul R S :=")
    if module == "AffineCurveDensity" and "let R := MvPolynomial (Fin d) ℂ" in block:
        block = block.replace("let _ : Algebra R A := g.toRingHom.toAlgebra",
                              "letI aRA : Algebra R A := g.toRingHom.toAlgebra\n"
                              "  letI : Module R A := @Algebra.toModule R A _ _ aRA")
        block = block.replace("have : Module.Finite R A :=", "letI : Module.Finite R A :=")
        block = block.replace("have : FaithfulSMul R A :=", "letI : FaithfulSMul R A :=")
    return block


def make_open_filter(sources, required):
    known = set().union(*(set(re.findall(r"^namespace ((?:OMA\.)?MDO4\.[\w.]+)", s, re.M))
                          for s in sources.values()))

    @lru_cache(maxsize=None)
    def used(name):
        return any(k == name or k.startswith(name+".") or ("."+name+".") in k or k.endswith("."+name)
                   for k in required)

    def used_namespace(short, term=""):
        found = [ns for ns in known if ns == short or ns.endswith("."+short)]
        return not found or any(used(ns+"."+term if term else ns) for ns in found)

    def filter_open(block):
        if block.startswith("open scoped "):
            return block
        match = re.fullmatch(r"open (\w[\w.]*)\s*\(([^()]*)\)",block,re.S)
        if match:
            names = [word for word in match[2].split() if used_namespace(match[1],word)]
            return "open " + match[1] + " (" + " ".join(names) + ")" if names else ""
        if re.fullmatch(r"open [\w. ]+", block):
            names = [word for word in block.split()[1:] if used_namespace(word)]
            return "open " + " ".join(names) if names else ""
        return block
    return filter_open


def selected_modules(build, inventory, ordinary, parent, include_solution=True, *, root_module="FourDimensional"):
    src = build / "MDO4"
    source_rows = inventory.read_text(encoding="utf8").splitlines()
    required = {line.split("\t")[1] for line in source_rows}
    early_rows, late_rows = source_stages(inventory, ordinary, (src, HERE))
    early, late = spans(early_rows, required), spans(late_rows, required)
    for mod in early.keys() & late.keys():
        late[mod] -= early[mod]
    late = {mod: chosen for mod, chosen in late.items() if chosen}
    changed = {name.removeprefix(ASSEMBLY_PREFIX) for name in required if name.startswith(ASSEMBLY_PREFIX)}
    originals = (ordinary / "old.tsv").read_text(encoding="utf8").splitlines()
    edits = spans((line for line in originals if line.split("\t")[1] in changed),required)
    selected = set(early) | set(late)
    if any(line.split("\t")[1] in {"OMA.MDO4.CompactOrdinarySigns.cases", "OMA.MDO4.CompactOrdinarySigns.evaluate_pos"}
           for line in source_rows):
        selected.add("CompactOrdinarySigns")
    sources = {p.stem: restore_private_aliases(p.stem, strip_comments(p.read_text(encoding="utf8")))
               for p in src.glob("*.lean")}
    reduction = HERE.parents[1]/"reductions"/(PARENT+".R1.lean")
    sources["ChildReduction"] = strip_comments(reduction.read_text(encoding="utf8"))
    early_names = {row.split("\t")[1] for row in early_rows}
    open_filters = (make_open_filter(sources, early_names), make_open_filter(sources, required))
    seen, order = set(), []

    def visit(mod):
        if mod in seen:
            return
        seen.add(mod)
        for dep in re.findall(r"^import MDO4\.(\w+)", sources[mod], re.M):
            visit(dep)
        if mod in selected:
            order.append(mod)

    if parent:
        visit("ChildReduction")
    visit(root_module)
    if set(order) != selected:
        raise ValueError(f"Missing modules in source order: {selected-set(order)}")
    stages = [(mod, early[mod], False) for mod in order if mod in early]
    stages += [(mod,late.get(mod,set()),True) for mod in order if mod in late or mod == "CompactOrdinarySigns"]
    output = {}
    for mod, chosen, later in stages:
        filter_open = open_filters[int(later)]
        key = mod + "~late" if mod in output else mod
        if mod == "CompactOrdinarySigns":
            output[key] = PUBLIC_ENTRY + "\n"
            continue
        lines, pending, limits = [], [], {}
        for lo,hi,block in commands(sources[mod]):
            first = re.sub(r"^@\[[^\]]*\]\s*", "",block,count=1).lstrip()
            if first.startswith("import "):
                continue
            if not first or first.startswith(("omit ","include ")) and first.endswith(" in"):
                pending.append(block)
                continue
            if first.startswith("set_option "):
                if first.endswith(" in"):
                    pending.append(block)
                elif match := LIMIT.fullmatch(first):
                    limits[match[1]] = match[2]
                continue
            if first.startswith("open "):
                block = filter_open(block)
                if not block:
                    continue
            if DECL.match(first):
                if not chosen.intersection(range(lo,hi+1)):
                    pending.clear()
                    continue
                block = local_instances(mod,block)
                if mod == "RectangleRemainderSigns":
                    block = block.replace("CompactOrdinarySigns.assembly.OMA.MDO4.", "")
                if later and edits.get(mod,set()).intersection(range(lo,hi+1)):
                    block = replace_sign_calls(block)
                scoped = "\n".join(pending)
                lines.extend(f"set_option {k} {v} in" for k,v in limits.items()
                             if not re.search(r"\b"+re.escape(k)+r"\b", scoped))
            lines += pending + block.splitlines() + [""]
            pending.clear()
        output[key] = "\n".join(lines) + "\n"
    if include_solution:
        entry = "FourDimensionalParent" if parent else "RemainingH2"
        source = (HERE / "entries" / (entry+".lean")).read_text(encoding="utf8")
        output[next(reversed(output))] += "theorem OMA.solution" + strip_comments(source).split("theorem OMA.solution")[1] + "\n"
    header = ("import " + (PARENT_MODULE if parent else CHILD_MODULE) + "\nimport Mathlib\n\n"
              "/-! Forward fixed-unitary contact growth and its reduction to the canonical budget. -/\n\n")
    return header, output
