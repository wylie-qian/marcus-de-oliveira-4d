"""Use checked chart remainders and sparse radial tables in assembled MDO4 proofs."""
from argparse import ArgumentParser
from ast import literal_eval
from hashlib import sha256
from pathlib import Path
import re

import SparseTermEncoding as sparse


HERE = Path(__file__).resolve().parent
# Each entry gives the degree box and the checked widths for the two interval branches.
UNIT_BOX = {
    "DisjointCone24Part1": ((4, 3, 3, 2, 2), (19, 14)),
    "DisjointCone24Part2": ((4, 3, 3, 2, 2), (18, 14)),
    "DisjointCone24Part3": ((4, 3, 3, 2, 2), (14, 13)),
    "DisjointCone28Part1": ((4, 3, 3, 2, 2), (19, 15)),
    "DisjointCone28Part2": ((4, 3, 3, 2, 2), (20, 15)),
    "DisjointCone28Part3": ((4, 3, 3, 2, 2), (19, 15)),
    "DisjointCone28Part4": ((4, 3, 3, 2, 2), (14, 14)),
}

CROSSED_CONTROL = """private def computedControl (L : ℕ) (includeCrossed : Bool) : Expr 5 :=
  if includeCrossed then .mul (.mul (power c (L-4)) (power Z (L-8))) extra else constant 0

def computedCheck (box : Fin 5 → ℕ) (w L : ℕ) (flag : Bool) (p : List (Term 5)) : Bool :=
  CompactChartRemainder.projectiveCheck box w L (if flag then 2 else 1)
    ThreePrincipalCrossed.large p (computedControl L flag)

theorem computed_nonneg (box : Fin 5 → ℕ) (w L : ℕ) (flag : Bool) (p : List (Term 5))
    (checked : computedCheck box w L flag p = true) (x z : Fin 5 → ℝ) (hz : ∀ i, 0 ≤ z i)
    (rep : Represents ThreePrincipalCrossed.large x z) (h : ThreePrincipalCrossed.signs z) :
    0 ≤ value x p := by
  apply CompactChartRemainder.projective_nonneg box w L (if flag then 2 else 1)
    _ _ _ checked x z hz rep
  have hC : 0 ≤ c.value z := by
    simpa [c,Expr.value] using (add_nonneg (by norm_num : (0:ℝ) ≤ 1) (hz 2))
  have hZ : 0 ≤ Z.value z := by
    simp only [Z,Expr.value,constant_value,coordinate_value,Int.cast_one]
    linarith only [hz 0,hz 1]
  cases flag
  · simp [computedControl]
  · simpa [computedControl, Expr.value, power_value] using
      (mul_nonneg (mul_nonneg (pow_nonneg hC (L-4)) (pow_nonneg hZ (L-8))) (extra_nonneg z hz h))

"""


def namespace(source, name):
    full = "OMA.MDO4." + name
    start = "namespace " + full + "\n"
    end = "end " + full + "\n"
    if source.count(start) != 1 or source.count(end) != 1:
        raise ValueError(f"Expected one assembled scope for {full}")
    a = source.index(start)
    b = source.index(end, a) + len(end)
    return source[a:b]


def single(source, pattern, replacement):
    result, amount = re.subn(pattern, replacement, source, flags=re.M)
    if amount != 1:
        raise ValueError((pattern, amount))
    return result


def unit(source):
    name = re.search(r"^namespace OMA\.MDO4\.(\w+)\n", source, flags=re.M)[1]
    m = re.search(r"UnitIntervalCone\.check (\d+) (\d+)", source)
    d, radix = m.groups()
    ds, widths = UNIT_BOX[name]
    box = "![" + ",".join(map(str, ds)) + "]"
    widths = iter(widths)
    source = single(source, r"UnitIntervalCone\.Certificate (\d+)",
                    r"CompactChartRemainder.UnitCertificate 5 \1")
    source, n = re.subn(r"⟨([1-9][0-9]*),\s*\[[^\[\]]*\],\s*!\[",
                        lambda a: f"⟨{box},{next(widths)},{a[1]}, ![", source)
    if n != 2:
        raise ValueError(f"Expected two interval certificates for {name}, found {n}")
    source = single(source, rf"UnitIntervalCone\.check {d} {radix}", f"CompactChartRemainder.unitCheck {radix}")
    return single(source, rf"UnitIntervalCone\.nonneg {d} {radix}", f"CompactChartRemainder.unit_nonneg {radix}")


def crossed_core(source):
    a = source.index("private def num (L radix")
    stop = source.index("end OMA.MDO4.CrossedChartSign", a)
    return source[:a] + CROSSED_CONTROL + source[stop:]


def crossed(source, width=64):
    m = re.search(r"CrossedChartSign\.check (\d+) (\d+) (\d+) (true|false) p remainder", source)
    d, L, radix, flag = m.groups()
    box = f"![{d},{d},{d},2,2]"
    source = single(source, r"^private def remainder : List ℕ := \[[^\[\]]*\]\n\n", "")
    source = single(source, rf"CrossedChartSign\.check {d} {L} {radix} {flag} p remainder",
                    f"CrossedChartSign.computedCheck {box} {width} {L} {flag} p")
    return single(source, rf"CrossedChartSign\.nonneg {d} {L} {radix} {flag} p remainder",
                  f"CrossedChartSign.computed_nonneg {box} {width} {L} {flag} p")


def packed_triangle(source, dictionary):
    a = source.index("def coefficients ")
    b = source.index("def remainder01 ", a)

    def one(m):
        rows = sparse.terms_of(m[0])
        radices, data = sparse.encode(rows, dictionary)
        sparse.require(sparse.decode(radices, data, dictionary) == list(rows),
                       "Radial table failed to round-trip")
        box = "![" + ",".join(map(str, radices)) + "]"
        payload = hex(int.from_bytes(data, "little"))
        return f"(OMA.MDO4.PackedProofTables.read {box} {len(rows)} {payload})"

    values, count = sparse.TABLE.subn(one, source[a:b])
    sparse.require(count == 9, f"Expected nine radial tables, found {count}")
    return source[:a] + values + source[b:]


def transformed(source):
    packed = namespace(source, "PackedProofTables")
    dictionary = literal_eval(re.search(r"private def dictionary : Array.+:= #([^\n]+)", packed)[1])
    changes = [("CrossedChartSign", crossed_core), ("SixCrossedLarge1", crossed), ("SixCrossedLarge2", crossed),
               ("SixChamberTriangleData", lambda s: packed_triangle(s, dictionary))]
    changes.extend((name, unit) for name in UNIT_BOX)
    for name, rewrite in changes:
        region = namespace(source, name)
        source = source.replace(region, rewrite(region), 1)

    core = (HERE / "CompactChartRemainder.lean").read_text(encoding="utf-8")
    core = re.sub(r"^import .*\n", "", core, flags=re.M)
    core = re.sub(r"/-!?.*?-/\s*", "", core, flags=re.S)
    split = core.index("structure UnitCertificate")
    prefix = core[:core.index("theorem left_nonneg")]
    projective = core[:split] + "end OMA.MDO4.CompactChartRemainder\n\n"
    interval = prefix + core[split:] + "\n"
    verify = "namespace OMA.MDO4.CrossedChartSign\n"
    unit_scope = "end OMA.MDO4.UnitIntervalCone\n"
    source = source.replace(verify, projective + verify, 1)
    return source.replace(unit_scope, unit_scope + interval, 1)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("candidates", nargs="+", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    for src in args.candidates:
        out = args.output / src.name
        if out.resolve() == src.resolve():
            raise ValueError(f"Choose a separate output directory for {src.name}")
        raw = src.read_bytes()
        new = transformed(raw.decode("utf-8")).encode("utf-8")
        out.write_bytes(new)
        print(f"{src.name}: {len(raw):,} to {len(new):,} bytes, "
              f"saved {len(raw)-len(new):,}; SHA-256 {sha256(new).hexdigest()}")


if __name__ == "__main__":
    main()
