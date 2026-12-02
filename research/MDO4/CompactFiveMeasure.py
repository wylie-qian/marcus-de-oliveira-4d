"""Measure source lines reachable through the expanded and compact five-axis signs."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from pathlib import Path

from FiveChamberData import HERE
from IsoclinicGlobal import require


def read_spans(path):
    result = defaultdict(set)
    for line in path.read_text(encoding="utf8").splitlines():
        module, _, span = line.split("\t")
        first, last = map(int, span.split("-"))
        result[module].update(range(first-1, last))
    return result


def measure(directory, sources):
    common, old, new = [read_spans(directory / f"{name}.tsv") for name in ("common", "expanded", "compact")]
    by_module = Counter()
    source_module = {}
    for module in common.keys() | old.keys() | new.keys():
        filename = module.removeprefix("MDO4.").replace(".", "/") + ".lean"
        path = next((root / filename for root in [*sources, HERE] if (root / filename).is_file()), None)
        require(path is not None, f"No source file for {module}")
        source_module[module] = [len(line.encode()) for line in path.read_text(encoding="utf8").splitlines(keepends=True)]
        end = max(common[module] | old[module] | new[module])
        require(end < len(source_module[module]), f"Source for {module} does not match the compiled ranges in {path}")

    def size(spans):
        return sum(sum(source_module[module][i] for i in lines) for module, lines in spans.items())

    def difference(footprint):
        return {module: lines - common[module] for module, lines in footprint.items()}

    extra = [(label, difference(footprint)) for label, footprint in (("Expanded", old), ("Compact", new))]
    shared = size(common)
    print(f"Common reachable source: {shared} UTF-8 bytes")
    for label, spans in extra:
        by_module.clear()
        for module, lines in spans.items():
            by_module[module] = sum(source_module[module][i] for i in lines)
        print(f"{label}: marginal {size(spans)} bytes, combined {shared + size(spans)} bytes")
        for module, count in by_module.most_common(10):
            if count:
                print(f"  {module}: {count}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("inventory", type=Path)
    parser.add_argument("--sources", type=Path, action="append", default=[],
                        help="source override root for declarations compiled from another checkout")
    args = parser.parse_args()
    measure(args.inventory, args.sources)
