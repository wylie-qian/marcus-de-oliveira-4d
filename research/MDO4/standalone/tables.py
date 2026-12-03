"""Pack typed polynomial literals in an in-memory single-file Lean proof candidate."""
from collections import Counter
import re

import SparseTermEncoding as sparse
from CompactPrincipalSigns import GROUPS, data_source, render, simplex_vertices
from SectionTree import FAMILIES, read_sections, render_data, shared_trees, source_section
from standalone.source import strip_comments
from verify import HERE


HEAD = re.compile(r"^\s*(?:private |noncomputable )*def [\w₀-₉]+\s*:\s*List\s*\(\s*"
                  r"(?:SectionPolynomial\.)?Term (\d+)\s*\)\s*:=\s*", re.M)
DECL = re.compile(r"^(?:(?:private|noncomputable|local|protected) )*"
                  r"(?:def|theorem|lemma|structure|end|namespace|open|set_option)\b", re.M)


def inline(body):
    return re.sub(r"^import [^\n]+\n", "", strip_comments(body), flags=re.M).strip() + "\n\n"


def principal_modules():
    paths = [p for group in GROUPS for p in HERE.glob(group+"[0-9]*.lean")]
    dictionary = sparse.codebook(sparse.literal_tables(paths)[0])
    vertices = simplex_vertices()
    modules = {p.stem: inline(render(p,vertices,dictionary)[0]) for p in paths}
    return inline(data_source(dictionary)), modules


def nested_tables(body):
    positions = [m.start() for m in DECL.finditer(body)]
    for lo, hi in zip(positions, positions[1:]+[len(body)]):
        line = body[lo:hi].split("\n",1)[0]
        cert = re.search(r":\s*(?:List\s*\(\s*)?(?:\w+\.)*Certificate\s+(\d+)\s+(\d+)", line)
        vec = re.search(r":\s*Fin\s+\d+\s*→\s*List\s*\(\s*(?:SectionPolynomial\.)?Term (\d+)\s*\)", line)
        pairs = re.search(r":\s*List\s*\(\s*(?:SectionPolynomial\.)?Term\s+(\d+)\s*×\s*Fin\s+(\d+)\s*\)", line)
        kind = cert or vec or pairs
        if not kind:
            continue
        dimension = int(kind[1])
        for pattern, tagged in ((sparse.TABLE,False), (sparse.TAGGED_TABLE,True)):
            if (tagged and vec) or (not tagged and pairs):
                continue
            for arr in pattern.finditer(body, lo, hi):
                if body[arr.start()-1] == "!" or len(arr[0].encode()) < 100:
                    continue
                tag = None
                if tagged:
                    upper = int((cert or pairs)[2])
                    rows = [(tuple(map(int,e.split(","))),int(c),int(j))
                            for c,e,j in re.findall(sparse.TAGGED_TERM,arr[0])]
                    if any(len(e) != dimension or not 0 <= j < upper for e,_,j in rows):
                        raise ValueError(f"Invalid tagged table in {line}")
                    table = tuple((e+(j,),c) for e,c,j in rows)
                    tag = dimension, upper
                else:
                    table = sparse.terms_of(arr[0])
                    if any(len(e) != dimension for e,_ in table):
                        raise ValueError(f"Invalid exponent vector in {line}")
                yield arr.start(), arr.end(), table, tag


def term_tables(body):
    for match in HEAD.finditer(body):
        arr = sparse.TABLE.match(body, match.end())
        if not arr or len(arr[0].encode()) < 100:
            continue
        table = sparse.terms_of(arr[0])
        if any(len(e) != int(match[1]) for e,_ in table):
            raise ValueError(f"Invalid exponent vector after {match[0]}")
        yield arr.start(),arr.end(),table,None
    yield from nested_tables(body)


def pack(modules, principals, tree):
    principal_data, signs = principals
    for name, proof in signs.items():
        if name in modules:
            modules[name] = proof
            if name+"~late" in modules:
                modules[name+"~late"] = ""
    modules["ProjectiveSection"] = (inline((HERE / "ProjectiveSection.lean").read_text(encoding="utf8")) +
                                    inline((HERE / "CompactPrincipalSigns.lean").read_text(encoding="utf8")))
    if "ProjectiveSection~late" in modules:
        modules["ProjectiveSection~late"] = ""
    if tree:
        modules["SectionPolynomial"] += (inline((HERE / "SectionTree.lean").read_text(encoding="utf8")) +
                                         inline(tree))
        for s, name, count in FAMILIES:
            owners = [m for m in modules if m.split("~")[0] == name+"SectionData" and "def terms :" in modules[m]]
            if len(owners) > 1:
                raise ValueError(f"Multiple public term definitions for {name}")
            for owner in owners:
                modules[owner] = source_section(modules[owner],s,count)
    counts = Counter()
    matches = {}
    seen_section = False
    for mod, body in modules.items():
        if mod == "SectionPolynomial":
            seen_section = True
            continue
        if not seen_section:
            continue
        items = sorted(term_tables(body))
        if any(b > p for (_,b,_,_), (p,_,_,_) in zip(items,items[1:])):
            raise ValueError(f"Overlapping table replacements in {mod}")
        counts.update(table for _,_,table,_ in items)
        matches[mod] = items
    dictionary = sparse.codebook(sorted(counts))
    common = ["namespace OMA.MDO4.PackedProofTables", "",
              "private def dictionary : Array (ℤ × ℤ) := #[" + ", ".join(f"({x},{y})" for x,y in dictionary) + "]", "",
              "def read {s : ℕ} (bases : Fin s → ℕ) (length packed : ℕ) : List (SectionPolynomial.Term s) :=",
              "  SparseTermEncoding.decode dictionary bases length packed", ""]
    replacement = {}
    for i,table in enumerate(sorted(counts)):
        dims, data = sparse.encode(table, dictionary)
        if sparse.decode(dims,data,dictionary) != list(table):
            raise ValueError(f"Packed table {i} differs from its source")
        expr = "![" + ",".join(map(str,dims)) + "] " + str(len(table)) + " " + format(int.from_bytes(data,"little"),"#x")
        if counts[table] > 1:
            name = f"t{i}"
            common += [f"def {name} : List (SectionPolynomial.Term {len(dims)}) := read {expr}", ""]
            replacement[table] = "OMA.MDO4.PackedProofTables." + name
        else:
            replacement[table] = "OMA.MDO4.PackedProofTables.read " + expr
    common += ["end OMA.MDO4.PackedProofTables", ""]
    for mod, items in matches.items():
        body = modules[mod]
        for a,b,table,tag in reversed(items):
            expr = replacement[table]
            if tag:
                expr = f"OMA.MDO4.SparseTermEncoding.tagged (s := {tag[0]}) (n := {tag[1]}) (" + expr + ")"
            body = body[:a] + expr + body[b:]
        modules[mod] = body
    modules["SectionPolynomial"] += (inline((HERE / "SparseTermEncoding.lean").read_text(encoding="utf8")) +
                                     "\n".join(common) + "\n" + principal_data)


def section_tree_data():
    return render_data(*shared_trees(read_sections()))
