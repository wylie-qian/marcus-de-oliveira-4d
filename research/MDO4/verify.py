"""Compile and audit the local results after running the project checker on the merged H1."""
from argparse import ArgumentParser
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FC = Path(os.environ.get("OMA_FC", ROOT / ".oma" / "formal-conjectures")).resolve()
H1 = ROOT / "proofs" / "DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H1.lean"
MODULES = ("Weights", "PairMarginal", "AssignmentVariance", "AssignmentVarianceWitness", "WeightedRowBound", "WeightedRowWitness", "JointTwoRowTests", "MatchingDisk", "Gram", "Certificate", "ZeroDiagonal", "Flat",
           "FacetBoundData", "FacetBound", "Neighborhood", "DenseNodes", "Repeated",
           "MergedH1", "Closure", "PhaseMinor", "LiftedBlocks", "RealReduction", "ThreePhase",
           "FourPhase", "RealEndpoints", "RealSupport", "RationalUnitary", "RealRational",
           "CayleyMinor", "CayleySupport", "SevenFacet", "PairCoherence", "ConditionalSupport",
           "Isoclinic", "RelaxedWitness", "RelaxedOrdersData", "RelaxedOrders", "OrthogonalFiber",
           "SparseRow", "QuaternionCover", "QuaternionFacet", "WitnessSpectrum",
           "SpectralOrbitScalar", "SpectralOrbit", "ParametricGram", "SpectralMatching",
           "SpectralFace", "SpectralContact", "IsoclinicGlobal", "ContactFiber", "SpectralBoundary",
           "PrincipalBudget", "RankTwoSupport", "SpectralCubic", "BlockGapCoordinates", "ProductCone",
           "HermitianInterval", "RealProducts", "ContactLimit", "SpectralHeight", "SpectralInertia",
           "BlockConeGeneration", "BlockGapRelabel", "HalfPlanePick", "HalfPlaneLimit",
           "ContactContinuation", "ContactGrowth", "RootDensity", "AffinePlaneImage",
           "AffineCurveDensity", "CurveContactGrowth", "SevenContactTarget", "CanonicalMatrixBudget",
           "CanonicalCrossedBudget", "SpectralRootOrder", "SpectralFiveCycles", "SpectralGeneric",
           "ContactOrbitData", "BudgetSymmetry", "ContactOrbitCover", "BudgetFiveCycles",
           "SimplexInterpolation", "SpectralEliminant", "SpectralEliminantContinuity",
           "MatchingDetCertificate", "OrdinaryPairBudget", "MixedPairFlags", "BudgetPrincipalMixed",
           "ContactCountBudget", "BudgetPrincipalPair", "BudgetPrincipalCross", "FiniteBudgetTarget",
           "SpectralTangent", "KroneckerCertificate", "ThreeAxisPositivity", "PolynomialBounds",
           "SpectralCoefficientBound", "EliminantAxisDegree", "SectionAxisDegrees", "ExactDeterminant",
           "SectionBudget", "SectionPolynomial", "TripleSectionData", "SectionSquareCertificate",
           "TripleKroneckerValue", "TripleSectionCertificate", "ThreeAxisBudget", "TenMaximizers",
           "KroneckerSlices", "SectionSquareSlices", "FourAxisFactors", "FourSectionData",
           "FourKroneckerValue", "FourSectionCertificate", "SectionSupportTable", "FourBudgetTable",
           "FourFactorTables", "PrincipalSectionPositivity", "NineMaximizers",
           "HessianReferenceSigns", "HessianReferenceData", "ReducedHeightData",
           "ReducedHeightValue", "FiveSectionData", "SectionDominance", "FiveSectionPositivity",
           "FiveSectionDeletion", "FiveSectionProjection", "FivePrincipalBernstein",
           "SectionFactorization", "SectionFactorBudget", "FiveFactorData", "FiveFactorBudget",
           "FiveBudgetTable", "SectionEmbedding", "SectionExpression", "SectionCombination",
           "FiveSubfaceFirst", "FiveSubfaceSecond", "FiveSubfaceThird", "FiveSubfaceFourth",
           "FiveSubfaceBudget", "FiveChamberCosts", "FiveGraphPrincipal", "FiveSignCases",
           "FiveChamberCertificate", "FiveChamberGenerators", "FiveChamberCoordinates",
           "FiveChamberStraight", "FiveChamberOrder", "FiveChamberUnitInterval",
           "FiveFractionalBudget", "FiveChamberFractional", "FiveCompleteSigns", "FiveKroneckerValue",
           "FiveSectionCertificate", "SixSectionData", "SixBudgetTable", "SixSectionPositivity",
           "SixFaceFirst", "SixFaceSecond", "SixFaceThird", "SixFaceFourth", "SixFaceFifth",
           "SixFaceSixth", "SixFaceBudget", "MixedCycleThirdValues", "MixedCycleThirdPolynomial",
           "MixedCycleThird", "SixMixedBudget", "EightMaximizers", "SharpSectionBoundData",
           "SharpSectionBound", "KroneckerBases", "HessianRootTube")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def head(path):
    return subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()


def check_pins():
    catalog = json.loads((ROOT / "data" / "catalog.json").read_text(encoding="utf-8"))
    if head(FC) != catalog["meta"]["upstreamCommit"]:
        raise ValueError("formal-conjectures differs from the repository pin")
    manifest = json.loads((FC / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib = next(package for package in manifest["packages"] if package["name"] == "mathlib")
    if head(FC / manifest["packagesDir"] / "mathlib") != mathlib["rev"]:
        raise ValueError("Mathlib differs from the formal-conjectures manifest")
    print(f"formal-conjectures {head(FC)}, mathlib {mathlib['rev']}", flush=True)


def public_theorems(path):
    """Collect the declarations in the local files' named top-level namespaces."""
    names, namespaces = [], []
    for line in path.read_text(encoding="utf-8").splitlines():
        if match := re.fullmatch(r"namespace ([\w.]+)", line):
            namespaces.append(match[1])
        elif namespaces and line == f"end {namespaces[-1]}":
            namespaces.pop()
        elif match := re.match(r"^(?:@\[[^\]]+\]\s+)*(?:theorem|lemma)\s+([^\s:{(]+)", line):
            names.append(".".join([*namespaces, match[1]]))
    return names


def dependency_order(roots, source_directory=None):
    """Include every local module imported by the selected proof entry points."""
    ordered = []
    seen = set()

    def add(module):
        if module in seen:
            return
        seen.add(module)
        if source_directory is None:
            source = H1 if module == 'MergedH1' else HERE / (module + '.lean')
        else:
            source = source_directory / (module + '.lean')
        for imported in re.findall(r'^import MDO4\.(\w+)', source.read_text(encoding='utf8'), re.M):
            add(imported)
        ordered.append(module)

    for root in roots:
        add(root)
    return tuple(ordered)


MODULES = dependency_order((*MODULES, 'SixVerifiedBudgets', 'FourDimensional', 'PrincipalCharts',
                            'HessianMatchingFamily', 'KernelPencilSign', 'SimpleRootKernelPlane', 'KernelBivector',
                            'HeightPositiveIndex'))


def verify_lean(build, modules=MODULES):
    package = build / "MDO4"
    package.mkdir()
    env = {**os.environ, "LEAN_PATH": str(build)}
    names = []
    for module in modules:
        source = H1 if module == "MergedH1" else HERE / f"{module}.lean"
        copy = package / f"{module}.lean"
        shutil.copyfile(source, copy)
        print(f"Lean  MDO4.{module}", flush=True)
        subprocess.run(["lake", "env", "lean", f"--root={build}", "-o", str(copy.with_suffix(".olean")),
                        str(copy)], cwd=FC, env=env, check=True)
        names.extend(["OMA.solution"] if module == "MergedH1" else public_theorems(source))
    audit = build / "Audit.lean"
    lines = [f"import MDO4.{module}" for module in modules]
    lines.append("/-! Audit the exported local proof statements. -/")
    lines.extend(f"#print axioms {name}" for name in names)
    audit.write_text("\n".join(lines) + "\n", encoding="utf-8")
    log = subprocess.check_output(["lake", "env", "lean", f"--root={build}", str(audit)],
                                  cwd=FC, env=env, encoding="utf-8", stderr=subprocess.STDOUT)
    found = {}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log):
        found[name] = {value.strip() for value in axioms.split(",") if value.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
        found[name] = set()
    if set(names) != set(found) or any(axioms - ALLOWED for axioms in found.values()):
        raise ValueError(f"Incomplete or unexpected axiom report\n{log}")
    print(f"Lean accepted {len(names)} public theorems. "
          f"Axioms used: {', '.join(sorted(set().union(*found.values())))}.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean-only", nargs="+", metavar="MODULE",
                        help="compile these local entry modules and their dependencies, then audit their theorems")
    options = parser.parse_args()
    check_pins()
    if options.lean_only:
        with tempfile.TemporaryDirectory(prefix="mdo4-lean-") as directory:
            verify_lean(Path(directory), dependency_order(options.lean_only))
        sys.exit(0)
    for script in ("Certificate.py", "Coupling.py", "TermCone.py", "FacetCertificate.py",
                   "Neighborhood.py", "RealSigns.py", "BlockCone.py", "CayleyGap.py",
                   "SevenFacet.py", "RelaxedWitness.py", "AssignmentVarianceWitness.py", "WeightedRowWitness.py",
                   "JointConditionalWitness.py", "PairedProjectionObstructions.py", "PairedImaginaryWitnesses.py",
                   "PrincipalDFFImaginaryCurve.py", "PairedSymmetricSingleton.py", "PairedHalfPrincipalSurface.py",
                   "WitnessNeighborhood.py",
                   "ParametricGram.py", "IsoclinicGlobalFamily.py", "SpectralOrbitTen.py",
                   "SpectralOrbitLimit.py", "SevenContacts.py", "HoldenAxes.py",
                   "HoldenTriples.py", "HoldenFourAxes.py", "HoldenFourCycleLine.py",
                   "ContactBudgets.py", "SpectralInertia.py", "SpectralRowObstruction.py"):
        subprocess.run([sys.executable, "-E", "-s", "-B", "-OO", str(HERE / script)], check=True)
    with tempfile.TemporaryDirectory(prefix="mdo4-lean-") as directory:
        verify_lean(Path(directory))
