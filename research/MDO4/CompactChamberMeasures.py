"""Measure the Lean sources and raw packed data replaced by the compact sign entrance."""

from FiveChamberData import HERE
from IsoclinicGlobal import require
from SparseTermEncoding import TABLE, codebook, encode, terms_of


GROUPS = (
    ("Straight", ("SixChamberStraight*.lean",), ("CompactChamberStraight*.lean", "CompactChamber76.lean")),
    ("Projected", ("SixChamberProjected*.lean",), ("CompactChamberProjected*.lean",)),
    ("Proper faces", ("SixFace*.lean",), ("CompactChamberFace*.lean",)),
    ("Extra", ("SixChamberExtra.lean",), ("CompactChamberExtra*.lean", "CompactChamberOrdered.lean")),
    ("Crossed and disjoint", ("SixChamberCrossed.lean", "SixChamberDisjoint.lean"),
     ("CompactChamberCrossed54.lean", "CompactChamberDisjoint57.lean")),
    ("DFF slopes", ("SixProjectedDFF*.lean", "SixDoubleCap.lean", "SixDoubleCapLow.lean"),
     ("CompactChamberDFF*.lean",)),
    ("Two singletons", ("SixTwoSingletonBernstein.lean",), ("CompactChamberSingleton*.lean",)),
    ("Dispatcher and shared checker", ("SixSignCases.lean",),
     ("CompactChamberSigns.lean", "CompactChamberTable.lean", "CompactChamberCertificate.lean")),
)


def matching_sources(patterns):
    return {p for pattern in patterns for p in HERE.glob(pattern)}


def sparse_tables(sources):
    return {terms_of(m[0]) for source in sources for m in TABLE.finditer(source)}


def source_bytes(sources):
    return sum(len(s.encode()) for s in sources)


def measure():
    sources = {p: p.read_text(encoding="utf8") for p in HERE.glob("*.lean")}
    shared = sources[HERE / "SixTwoSingletonData.lean"]
    boundary = shared.index("def boundary : List (Term 6)")
    certificate = shared.index("private def certificate1 : Certificate 5 24")
    removed = shared[boundary:shared.index("end OMA.MDO4.SixTwoSingletonData", certificate)]
    sources[HERE / "SixTwoSingletonData.lean"] = shared[:boundary]
    old, new = [], []
    used = set()
    for name, before, after in GROUPS:
        old_paths, new_paths = matching_sources(before), matching_sources(after)
        require(old_paths and new_paths and not used & (old_paths | new_paths), f"Overlapping or missing group: {name}")
        previous, compact = [sources[p] for p in old_paths], [sources[p] for p in new_paths]
        if name == "Two singletons":
            previous.append(removed)
        print(f"{name}: {source_bytes(previous)} -> {source_bytes(compact)} UTF-8 bytes")
        old.extend(previous)
        new.extend(compact)
        used.update(old_paths | new_paths)
    proof_files = matching_sources(("CompactChamber*.lean",)) - {HERE / "CompactChamberSignsAudit.lean"}
    require(proof_files <= used, "All compact proof files must belong to a measured group")
    common = sparse_tables(s for p, s in sources.items() if p not in used)
    old_tables, new_tables = map(sparse_tables, (old, new))
    dictionary = codebook(sorted(old_tables | common))

    def raw_bytes(tables):
        return sum(len(encode(t, dictionary)[1]) for t in tables - common)

    print(f"Total Lean source: {source_bytes(old)} -> {source_bytes(new)} UTF-8 bytes")
    print(f"Raw unique sparse table payload: {raw_bytes(old_tables)} -> {raw_bytes(new_tables)} bytes")


if __name__ == "__main__":
    measure()
