"""Render the exact harmonic projection on rows 1 and 6, sharing principal chart certificates."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from math import gcd
from pathlib import Path

from HoldenFiveCycles import divide_exact
from HoldenHarmonicProjection import harmonic_substitution
from SixPrincipalData import chart_source, decompose, lean_vec, project, section_terms, term


AXES = {1: (0, 1, 2, 3, 4, 7), 6: (0, 1, 2, 3, 7, 10)}
SLACK = {(0, 0, 0): 1, (1, 0, 1): -1, (0, 1, 1): -1}


def key(poly):
    return tuple(sorted(poly.items()))


def normalize(poly):
    content = gcd(*poly.values())
    return {e: c//content for e, c in poly.items()}, content


def candidates(poly):
    mon = tuple(min(e[i] for e in poly) for i in range(3))
    residue = {tuple(k-v for k, v in zip(e, mon)): c for e, c in poly.items()}
    options = [(mon, 0, residue)]
    while True:
        try:
            residue = divide_exact(residue, SLACK)
        except ValueError:
            break
        options.append((mon, len(options), residue))
    if any(mon):
        options.insert(0, ((0, 0, 0), 0, poly))
    return reversed(options)


def original(j):
    axes = AXES[j]
    pos = [axes.index(i) for i in (0, 1, 2, 3, 7)]
    spectator, = set(range(6))-set(pos)
    q = section_terms(j, axes)
    slices = defaultdict(dict)
    for e, c in q.items():
        slices[e[spectator]][tuple(e[k] for k in pos)] = c
    return pos, spectator, slices


def build():
    lookup, signs, rows = {}, [], {}
    for prior in (0, 7):
        polys = decompose(prior)[1]
        for i, poly in enumerate(polys):
            lookup.setdefault(key(poly), (f'SixPrincipal{prior}Part{i//4}', i, i == 0))
    for j in AXES:
        _, _, slices = original(j)
        for section_id, p in sorted(slices.items()):
            D = max(e[3]+e[4] for e in p)
            C = max(e[4] for e in p)
            transformed = harmonic_substitution(p, 3, 2, 3, 4)
            buckets = defaultdict(dict)
            for e, c in transformed.items():
                buckets[e[3:]][e[:3]] = c
            pieces = []
            for tail, coefficients in sorted(buckets.items()):
                # At t=0 the unshifted spectator slice contains the known positive
                # three-principal section times c^D r^C.
                strict = section_id == 0 and tail == (0, C)
                co, content = normalize(coefficients)
                for mon, slack, residue in candidates(co):
                    k = key(residue)
                    if k in lookup and (not strict or lookup[k][2]):
                        module, idx, strong = lookup[k]
                        break
                    try:
                        image = project(residue, strict, limit=12)
                    except ValueError:
                        continue
                    idx = len(signs)
                    module = f'SixHarmonicPrincipal{idx//3}'
                    strong = strict
                    signs.append((idx, residue, strict, image))
                    lookup[k] = module, idx, strong
                    break
                else:
                    raise ValueError(f'No positive principal certificate for row {j}, slice {section_id}, term {tail}')
                pieces.append((content, mon+tail, slack, module, idx, strong, strict))
            assert not section_id == 0 or any(s[-1] for s in pieces)
            d = max(max(e[0]+e[3]+e[4],e[1]+e[3]+e[4],e[2]+D,D,C+e[3]) for e in p)
            d = max(d, *(max(max(e[i]+m[i]+s for i in range(3)) for e in g)
                        for _,m,s,mod,idx,_,_ in pieces for g in [dict(next(k for k,h in lookup.items() if h[:2]==(mod,idx)))]))
            rows[j,section_id] = D, C, d, p, pieces
    return signs, rows


def slice_source(j, sid, data):
    D,C,d,p,pieces = data
    name = f'SixHarmonic{j}Slice{sid}'
    unique = sorted({(module,i,strong) for _,_,_,module,i,strong,_ in pieces})
    sources = sorted({m for m,_,_ in unique})
    low = [f'{m}.p{i}' for m,i,_ in unique]
    n = len(unique)
    terms = [(c,e,s,unique.index((m,i,strong))) for c,e,s,m,i,strong,_ in pieces]
    out = ['import MDO4.HarmonicSection',*(f'import MDO4.{m}' for m in sources),'',
           '/-! One spectator coefficient of the cleared harmonic section. -/','',f'namespace OMA.MDO4.{name}','',
           'open HarmonicSection (Parameters Piece first)','open SectionPolynomial (Term value)',
           '', 'set_option maxRecDepth 48000','set_option maxHeartbeats 20000000','',
           'def p : List (Term 5) := [', '  '+',\n  '.join(term(c,e) for e,c in sorted(p.items()))+']','',
           f'private def low : Fin {n} → List (Term 3) := {lean_vec(low)}','',
           f'private def weights : List (Piece {n}) := [','  '+',\n  '.join(f'⟨{term(c,e)}, {s}, {idx}⟩' for c,e,s,idx in terms)+']','',
           f'private theorem identity_checked : HarmonicSection.check {d} {D} {C} p low weights = true := by',
           '  decide +kernel','',
           'theorem sign (x z : Fin 5 → ℝ) (hz : Parameters x z)',
           '    (cover : ∃ c y, (∀ k, 0 ≤ y k) ∧ ProjectiveSection.Represents (PrincipalCharts.three c) (z ∘ first) y) :',
           ('    0 < value x p := by' if sid==0 else '    0 ≤ value x p := by'),
           f'  have hg (i : Fin {n}) : 0 ≤ value (z ∘ first) (low i) := by','    fin_cases i',
           *(f'    · exact ({m}.p{i}_pos _ cover).le' if strong else f'    · exact {m}.p{i}_nonneg _ cover' for m,i,strong in unique),
           f'  have h := HarmonicSection.sign_of_check {d} {D} {C} p low weights identity_checked x z hz hg']
    if sid==0:
        _,_,_,mod,idx,strong,_ = next(w for w in pieces if w[-1])
        i=unique.index((mod,idx,strong))
        out.extend([f'  obtain ⟨w,hw,hi⟩ : ∃ w ∈ weights, w.index = {i} := by decide +kernel',
                    '  apply h.2 ⟨w,hw,?_⟩','  rw [hi]',f'  exact {mod}.p{idx}_pos _ cover'])
    else:
        out.append('  exact h.1')
    return '\n'.join(out+['',f'end OMA.MDO4.{name}',''])


def row_source(j):
    pos, s, slices = original(j)
    k=len(slices)
    assert sorted(slices)==list(range(k))
    mods=[f'SixHarmonic{j}Slice{i}' for i in range(k)]
    name=f'SixHarmonicRow{j}'
    low=lean_vec([m+'.p' for m in mods])
    mon=lambda i:term(1,tuple(i if v==s else 0 for v in range(6)))
    out=[*(f'import MDO4.{m}' for m in mods),'import MDO4.SixSectionData','import MDO4.SectionCombination','',
         '/-! Assemble all spectator coefficients on the actual interior of the six-axis unitary support. -/','',
         f'namespace OMA.MDO4.{name}','','open SectionPolynomial (Term value)','open SixSectionData (terms axes)','',
         'set_option maxRecDepth 32000','set_option maxHeartbeats 12000000','',
         f'private def keep : Fin 5 ↪ Fin 6 := ⟨{lean_vec(pos)},by decide +kernel⟩',
         f'private def low : Fin {k} → List (Term 5) := {low}',
         f'private def high (i : Fin {k}) := SectionEmbedding.liftTable keep (low i)',
         f'private def pieces : List (Term 6 × Fin {k}) := ['+', '.join(f'({mon(i)},{i})' for i in range(1,k))+']','',
         f'private theorem identity_checked : SectionCombination.check 3 1 1 (terms {j}) high 0 [] pieces = true := by',
         '  decide +kernel','',f'theorem evaluate_pos (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i)',
         f'    (hc : (∑ i, x i * BlockGapCoordinates.ordinaryCost (weight U) (axes {j} i)) <',
         '      -BlockGapCoordinates.expectation (weight U) BlockGapCoordinates.exceptional) :',
         f'    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (terms {j})) := by',
         f'  have hcost := SectionEmbedding.restrict_budget U 0 HarmonicPrincipalBudget.axes (axes {j}) keep',
         '    (by decide +kernel) x (fun i => (hx i).le) hc',
         '  let V := BudgetSymmetry.stabilizerUnitary 0 U','  let y := x ∘ keep',
         '  have hy (i) : 0 < y i := hx (keep i)',
         '  obtain ⟨z,hz⟩ := HarmonicSection.exists_parameters y hy (HarmonicPrincipalBudget.reserve V y hy hcost)',
         '  have hcost₃ := SectionEmbedding.restrict_budget V 0 PrincipalCharts.firstThree HarmonicPrincipalBudget.axes',
         '    HarmonicSection.first (by decide +kernel) y (fun i => (hy i).le) hcost',
         '  have cover := PrincipalCharts.unitary_three (BudgetSymmetry.stabilizerUnitary 0 V) (y ∘ HarmonicSection.first)',
         '    (fun i => (hy _).le) hcost₃',
         '  rw [show y ∘ HarmonicSection.first = z ∘ HarmonicSection.first from funext hz.principal] at cover',
         f'  have hpos : 0 < value y (low 0) := {mods[0]}.sign y z hz cover',
         f'  have hn (i : Fin {k}) : 0 ≤ value y (low i) := by','    fin_cases i','    · exact hpos.le',
         *(f'    · exact {m}.sign y z hz cover' for m in mods[1:]),
         '  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial]',
         f'  apply SectionCombination.value_pos_of_check 3 1 1 (terms {j}) high 0 [] pieces identity_checked x (fun i => (hx i).le)',
         '  · simpa only [high,SectionEmbedding.value_lift keep keep.injective] using hpos',
         '  · intro p _','    simpa only [high,SectionEmbedding.value_lift keep keep.injective] using hn p.2','',f'end OMA.MDO4.{name}','']
    return '\n'.join(out)


def render(dest):
    signed,rows=build()
    for i in range(0,len(signed),3):
        name=f'SixHarmonicPrincipal{i//3}'
        (dest/(name+'.lean')).write_text(chart_source(name,signed[i:i+3],'SixHarmonicData.py'),encoding='utf8',newline='\n')
    for (j,s),row in rows.items():
        name=f'SixHarmonic{j}Slice{s}'
        (dest/(name+'.lean')).write_text(slice_source(j,s,row),encoding='utf8',newline='\n')
    for j in AXES:
        (dest/f'SixHarmonicRow{j}.lean').write_text(row_source(j),encoding='utf8',newline='\n')
    print(f'Wrote {len(signed)} additional principal certificates and {len(rows)} harmonic slices.')


if __name__ == '__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('destination',type=Path)
    render(parser.parse_args().destination)
