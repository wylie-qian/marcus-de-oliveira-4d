"""Compile the packed principal factors and audit every sign against its original interface."""
from argparse import ArgumentParser
import os
from pathlib import Path
import re
import subprocess
import tempfile

from IsoclinicGlobal import require
from verify import ALLOWED, FC, check_pins


def run(folder, dependencies, source, build=True):
    command = ["lake", "env", "lean", "--threads=1", "--root=" + str(folder)]
    if build:
        command += ["-o", str(source.with_suffix(".olean"))]
    command.append(str(source))
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, (folder, dependencies)))}
    result = subprocess.run(command, cwd=FC, env=env, encoding="utf8", stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(result.stdout)
    return result.stdout


def verify(directory, dependencies, folder):
    dictionary = folder / "PrincipalSignDictionary.lean"
    dictionary.write_bytes((directory / "CompactPrincipalData.lean").read_bytes())
    run(folder, dependencies, dictionary)
    files = sorted(directory.glob("Six*.lean"))
    require(len(files) == 45, "Expected the 45 packed principal sign modules")
    batches, guards, names = [], [], []
    for i in range(0, len(files), 5):
        imports, declarations = set(), []
        for path in files[i:i+5]:
            text = path.read_text(encoding="utf8").replace("import MDO4.CompactPrincipalData",
                                                           "import PrincipalSignDictionary")
            imports.update(re.findall(r"^import (\S+)", text, re.M))
            declarations.append(re.sub(r"^import [^\n]+\n", "", text, flags=re.M).replace("/-!", "/-"))
            for idx, sign, chart in re.findall(r"theorem p(\d+)_(pos|nonneg) : CompactPrincipalSigns.\w+ (three|small)", text):
                poly = f"OMA.MDO4.{path.stem}.p{idx}"
                proof = poly + "_" + sign
                owner = "PrincipalCharts" if chart == "three" else "ThreePrincipalCrossed"
                relation = "<" if sign == "pos" else "≤"
                guards.extend([f"example (x : Fin 3 → ℝ) (h : ∃ c y, (∀ k, 0 ≤ y k) ∧ Represents ({owner}.{chart} c) x y) :",
                               f"    0 {relation} SectionPolynomial.value x {poly} := {proof} x h",
                               "#print axioms " + proof])
                names.append(proof)
        name = f"PrincipalSignBatch{i//5:02}"
        module = folder / (name + ".lean")
        body = [*("import " + m for m in sorted(imports)), "", "/-! Signs of projective numerators. -/",
                "", *declarations]
        module.write_text("\n".join(body), encoding="utf8", newline="\n")
        run(folder, dependencies, module)
        print("Lean", name, flush=True)
        batches.append(name)
    require(len(names) == len(set(names)) == 145, "Missing or duplicated polynomial statements")
    audit = folder / "AuditPrincipalSigns.lean"
    body = [*("import " + b for b in batches), "", "/-! Check every original sign interface. -/",
            "open OMA.MDO4", "open ProjectiveSection (Represents)", *guards, ""]
    audit.write_text("\n".join(body), encoding="utf8", newline="\n")
    log = run(folder, dependencies, audit, build=False)
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
    require(len(reports) == len(names) and set(names) == {name for name, _ in reports}, "Incomplete axiom audit")
    axioms = {a.strip() for _, used in reports for a in used.split(",")}
    require(axioms <= ALLOWED, f"Unexpected axioms {axioms - ALLOWED}")
    print(f"Checked {len(names)} original sign interfaces with axioms {sorted(axioms)}.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("generated", type=Path, help="output directory of CompactPrincipalSigns.py --packed")
    parser.add_argument("dependencies", type=Path, help="compiled MDO4 tree including CompactPrincipalSigns and SparseTermEncoding")
    args = parser.parse_args()
    check_pins()
    with tempfile.TemporaryDirectory(prefix="mdo4-principal-signs-") as work:
        verify(args.generated.resolve(), args.dependencies.resolve(), Path(work))
