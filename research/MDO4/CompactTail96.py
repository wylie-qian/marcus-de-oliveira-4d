"""Check shared metadata and small exact sign blocks for section 96."""

from argparse import ArgumentParser
from itertools import product
from math import comb, prod
from pathlib import Path
import re
from time import perf_counter

from IsoclinicGlobal import require
from SixChamberData import load_inputs
from SixRow96ChartsData import charts, exponent_sum
from SparseTermEncoding import codebook, encode, literal_tables, verify as verify_encoding


DEGREES = (3, 3, 3, 2, 2, 2)
BOXES = ((3, 3, 3), (9, 3, 3), (16, 5, 3), (26, 10, 5), (7, 28, 7))
WIDTHS = (21, 26, 32, 47, 49)
WEIGHTS = tuple(tuple(comb(5, k)-comb(i, k) for i in range(6)) for k in range(1, 6))
CROSSED = tuple(product(range(3), repeat=3))
ZERO = (0, 0, 0)
ANCHOR = (0, 0, 1, *ZERO)
HERE = Path(__file__).resolve().parent


def shape(factor):
    return tuple(max(e[i] for e in factor) for i in range(6))


def metadata(table, chart, box, bits):
    """Bound every weighted polynomial before evaluating its signs."""
    factors = [*map(lambda pair: pair[0], chart), *map(lambda pair: pair[1], chart)]
    height = [sum(map(abs, f.values())) for f in factors]
    degrees = [shape(f) for f in factors]
    envelope = tuple(max(abs(row[j]) for row in WEIGHTS) for j in range(6))

    def exponents(e):
        return (*e, *(n-a for n,a in zip(DEGREES,e,strict=True)))

    mass = 0
    bounds = (*box, 2, 2, 2)
    for e, magnitude in [(ANCHOR, 1), *((e, abs(v)*envelope[exponent_sum(e)]) for e,v in table.items())]:
        powers = exponents(e)
        require(min(powers) >= 0 and e[0]+e[1]+e[5] <= 6, "Unexpected source exponent")
        for i,bound in enumerate(bounds):
            require(sum(d[i]*k for d,k in zip(degrees,powers,strict=True)) <= bound,
                    "Cleared term exceeds its degree box")
        mass += magnitude * prod(a**k for a,k in zip(height,powers,strict=True))
    require(mass < 1 << bits, "Common coefficient envelope exceeds its height limit")
    require(max(height) < 64 and all(max(d) < 4 for d in degrees), "Metadata field overflow")
    codes = tuple(m+sum(d << (6+2*i) for i,d in enumerate(p)) for m,p in zip(height,degrees,strict=True))
    return mass, codes


def split_chart(chart):
    """Remove each crossed parameter's linear numerator and logistic denominator."""
    singleton, caps = [], []
    for axis,(num,den) in enumerate(chart):
        e = tuple(int(i+3 == axis) for i in range(3))
        n = {k[:3]: v for k,v in num.items()}
        d = {k[:3]: v for k,v in den.items() if k[3:] == ZERO}
        cap = any(k[3:] != ZERO for k in den)
        expected = {k+ZERO: v for k,v in d.items()}
        if cap:
            require(axis >= 3, "Unexpected crossed factor in a singleton denominator")
            expected.update({k+e: v for k,v in d.items()})
        require({k+e: v for k,v in n.items()} == num and expected == den,
                "Chart factor does not have the required crossed dependence")
        singleton.append((n,d))
        if axis >= 3:
            caps.append(int(cap))
    return singleton, tuple(caps)


def sign_blocks(table, chart, box, width):
    """Use integer binomial coefficients to extract the crossed powers exactly."""
    singleton, caps = split_chart(chart)
    places = (1, box[0]+1, (box[0]+1)*(box[1]+1))
    slots = prod(n+1 for n in box)
    stride = width+1

    def encode(poly):
        return sum(v << (stride*sum(a*b for a,b in zip(places,e,strict=True))) for e,v in poly.items())

    powers = []
    for (n,d), degree in zip(singleton, DEGREES, strict=True):
        num,den = encode(n),encode(d)
        powers.append(tuple(num**i*den**(degree-i) for i in range(degree+1)))
    pieces = dict.fromkeys(CROSSED, 0)
    for e,v in table.items():
        if exponent_sum(e) < 5:
            pieces[e[3:]] += v*prod(powers[i][k] for i,k in enumerate(e[:3]))
    for g in CROSSED:
        pieces[g] *= prod(powers[i+3][k] for i,k in enumerate(g))
    anchor = prod(powers[i][k] for i,k in enumerate(ANCHOR))

    limit = 1 << (stride*slots)
    high = ((limit-1)//((1 << stride)-1)) << width
    longest = 0
    for h in CROSSED:
        def multiplicity(g):
            return prod(comb(2-u,v-u)*cap**(v-u) if u<=v else 0
                        for u,v,cap in zip(g,h,caps,strict=True))

        lower = [(sum(g),g,multiplicity(g)) for g in CROSSED if sum(g)<5]
        correction = multiplicity(ZERO)*anchor
        for row in WEIGHTS:
            packed = sum(row[r]*m*pieces[g] for r,g,m in lower if m)-correction
            require(0 <= packed < limit and packed & high == 0, "Negative packed coefficient")
            longest = max(longest, packed.bit_length())
    return slots, longest


def chart_source():
    """Emit a smaller source file with the existing chart declarations and types."""
    chart_rows = [[(tuple(sorted(n.items())),tuple(sorted(d.items()))) for n,d in chart] for chart in charts()]
    tables = sorted({table for row in chart_rows for pair in row for table in pair})
    indices = {table: i for i,table in enumerate(tables)}
    dictionary = codebook(tables)
    verify_encoding(tables,dictionary)

    def vector(values):
        return "![" + ",".join(map(str, values)) + "]"

    def decoded(table):
        dims, packed = encode(table, dictionary)
        return f"  SparseTermEncoding.decode dictionary {vector(dims)} {len(table)} 0x{int.from_bytes(packed,'little'):x}"

    return "\n".join([
        "import MDO4.SixRow96Radial", "import MDO4.SparseTermEncoding", "",
        "/-! Section 96 chart factors generated by `CompactTail96.py`. -/", "",
        "namespace OMA.MDO4.SixRow96ChartsData", "", "open scoped Matrix", "open SectionPolynomial (Term)", "",
        "private def dictionary : Array (ℤ × ℤ) := #[" + ",".join(f"({a},{b})" for a,b in dictionary) + "]", "",
        f"private def tables : Fin {len(tables)} → List (Term 6) := ![\n" + ",\n".join(map(decoded,tables)) + "]", "",
        f"private def numerators : Fin 5 → Fin 6 → Fin {len(tables)} := " +
        vector(vector(indices[n] for n,_ in row) for row in chart_rows),
        f"private def denominators : Fin 5 → Fin 6 → Fin {len(tables)} := " +
        vector(vector(indices[d] for _,d in row) for row in chart_rows), "",
        "def numerator (c : Fin 5) (i : Fin 6) : List (Term 6) := tables (numerators c i)",
        "def denominator (c : Fin 5) (i : Fin 6) : List (Term 6) := tables (denominators c i)", "",
        "def box : Fin 5 → Fin 6 → ℕ := " + vector(vector((*b,2,2,2)) for b in BOXES),
        "def bits : Fin 5 → ℕ := " + vector(WIDTHS), "",
        "end OMA.MDO4.SixRow96ChartsData", ""])


def run():
    table = load_inputs()[0][6][96][1]
    data = []
    start = perf_counter()
    for c,(chart,box,width) in enumerate(zip(charts(), BOXES, WIDTHS, strict=True)):
        mass, codes = metadata(table, chart, box, width)
        data.append(codes)
        slots, longest = sign_blocks(table, chart, box, width)
        print(f"Chart {c}: envelope {mass}, {slots} slots, maximum {longest} bits.")
    source = (HERE/"CompactTail96Bounds.lean").read_text(encoding="utf8").split("private def factorMass",1)[0]
    rows = re.findall(r"!\[([\d,]+)\]\s*,?", source)
    require(tuple(tuple(map(int,row.split(","))) for row in rows) == tuple(data), "Lean metadata differs")
    print(f"Replayed 675 sign blocks and all degree and height envelopes in {perf_counter()-start:.3f}s.")
    tables, raw = literal_tables([HERE/"SixRow96ChartsData.lean"])
    packed = verify_encoding(tables, codebook(tables))
    print(f"The shared term encoder round trips {len(tables)} chart-factor tables, "
          f"with {packed} packed bytes for {raw} literal source bytes.")
    original = (HERE/"SixRow96ChartsData.lean").read_text(encoding="utf8")
    print(f"Chart source size: {len(original.encode())} original and {len(chart_source().encode())} packed bytes.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--chart-source", type=Path, help="write packed source for SixRow96ChartsData.lean")
    args = parser.parse_args()
    run()
    if args.chart_source is not None:
        args.chart_source.write_text(chart_source(), encoding="utf8", newline="\n")
