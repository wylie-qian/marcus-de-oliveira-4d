"""Reconstruct the small principal charts and the two large-chart numerators of row 8."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from math import comb, gcd
from pathlib import Path

from HoldenPrincipalProjection import opposite_facets
from IsoclinicGlobal import require
from SixPrincipalData import chart_source, code_list, nat_codes, project, section_terms, term


AXES = (0, 1, 2, 7, 8, 9)
CELLS = opposite_facets(3) + [0, 1]


def small_data(q):
    groups = defaultdict(dict)
    for e, c in q.items():
        if e[5]:
            groups[e[3:]][e[:3]] = c
    polys, pieces = [], []
    for tail, p in sorted(groups.items()):
        content = gcd(*p.values())
        primitive = {e: c//content for e, c in p.items()}
        if primitive not in polys:
            polys.append(primitive)
        pieces.append((tail, content, polys.index(primitive)))
    return polys, pieces


def binomial_two(n):
    for i in range(n + 1):
        for j in range(n - i + 1):
            yield i, j, comb(n, i)*comb(n-i, j)


def large_data(q):
    """Use the common factor c^4 Z^8, then subtract two explicit DFF generators."""
    original = [{e[:5]: v for e, v in q.items() if e[5] == k} for k in range(3)]
    p1 = Counter(original[1])
    p1.subtract(original[0])
    polys = [{e: v for e, v in p1.items() if v}, original[2]]
    H, M = 4, 8
    delta = {(0,0,0):2, (1,0,0):1, (0,1,0):1, (0,0,1):1, (1,1,1):-1}
    psi = {(0,0,0):2, (1,0,0):1, (1,1,1):-3, (2,1,1):-2}
    for i, k in enumerate((3,3,1)):
        psi[i,1,0] = psi[i,0,1] = k
    out = []
    for k, p in enumerate(polys, 1):
        multiple = 2 if k == 1 else 1
        num = Counter()
        for (a,b,c,d,e), v in p.items():
            require(a+b <= H and a+b+d+e <= M, 'principal multi-degree exceeds clearing factor')
            for i,j,m in binomial_two(M-a-b-d-e):
                for t in range(H+c-a-b+1):
                    num[a+i,b+j,t,d,e] += multiple*v*m*comb(H+c-a-b,t)
        if k == 1:
            # 2 Z^4 s^5 D E delta + Z^3 (3+2X+4Y) s^3 D E psi.
            for i,j,m in binomial_two(4):
                for (t,d,e), v in delta.items():
                    num[i,j,t+5,d+1,e+1] -= 2*m*v
            for i,j,m in binomial_two(3):
                for X,Y,h in ((0,0,3),(1,0,2),(0,1,4)):
                    for (t,d,e), v in psi.items():
                        num[i+X,j+Y,t+3,d+1,e+1] -= m*h*v
        require(min(num.values()) >= 0, 'negative coefficient in the large-chart remainder')
        out.append((p, {e: c for e,c in num.items() if c}))
    return out


def render_small(q, target):
    polys, pieces = small_data(q)
    owners = [f'SixCrossedSmall{i//3}' for i in range(len(polys))]
    for i in range(0, len(polys), 3):
        cases = [(j,polys[j],False,project(polys[j],False,12,CELLS)) for j in range(i,min(i+3,len(polys)))]
        path = target/(owners[i]+'.lean')
        path.write_text(chart_source(owners[i],cases,'SixCrossedData.py','small','ThreePrincipalCrossed',6),
                        encoding='utf8',newline='\n')
    out = [*(f'import MDO4.{m}' for m in dict.fromkeys(owners)), 'import MDO4.FiveCompleteSigns',
           'import MDO4.SixSectionData', 'import MDO4.SectionCombination', '',
           '/-! Strict row 8 sign below the distinguished principal threshold. -/', '',
           'namespace OMA.MDO4.SixCrossedSmallSign', '', 'open SectionPolynomial (Term value)',
           'open SixSectionData (axes terms)', '', 'set_option maxRecDepth 32000',
           'set_option maxHeartbeats 12000000','',
           'private def first : Fin 3 ↪ Fin 6 := ⟨![0,1,2],by decide +kernel⟩',
           'def face : Fin 5 ↪ Fin 6 := ⟨![0,1,2,3,4],by decide +kernel⟩','',
           'def anchor := SectionEmbedding.liftTable face (FiveSectionData.terms 3)','',
           'theorem anchor_pos : SectionFactorBudget.PositiveOnBudget (axes 8) anchor :=',
           '  SectionEmbedding.positive_lift 0 (FiveSectionData.axes 3) (axes 8) face face.injective',
           '    (by decide +kernel) _ (FiveCompleteSigns.evaluate_pos 3)','',
           f'private def low : Fin {len(polys)} → List (Term 3) := !['+
           ', '.join(f'{owner}.p{j}' for j,owner in enumerate(owners))+']',
           f'private def g : Fin {1+len(polys)} → List (Term 6) := Fin.cons anchor (fun j => SectionEmbedding.liftTable first (low j))',
           f'private def pieces : List (Term 6 × Fin {1+len(polys)}) := ['+
           ', '.join(f'({term(c,(0,0,0)+tail)}, {j+1})' for tail,c,j in pieces)+']','',
           'private theorem checked : SectionCombination.check 2 1 1 (terms 8) g 0 [] pieces = true := by decide +kernel','',
           'theorem sign (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (h : x 2 < 1)',
           '    (hc : (∑ i, x i * BlockGapCoordinates.ordinaryCost (weight U) (axes 8 i)) <',
           '      -BlockGapCoordinates.expectation (weight U) BlockGapCoordinates.exceptional) : 0 < value x (terms 8) := by',
           '  have H := SectionEmbedding.restrict_budget U 0 PrincipalCharts.firstThree (axes 8) first',
           '    (by decide +kernel) x hx hc',
           '  have hcover := ThreePrincipalCrossed.small_cover (x ∘ first) h',
           '    (PrincipalCharts.unitary_three _ _ (fun i => hx (first i)) H)',
           '  have anchor0 : 0 < value x anchor := by',
           '    simpa only [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial] using anchor_pos U x hx hc',
           f'  have hlow (j : Fin {len(polys)}) : 0 ≤ value (x ∘ first) (low j) := by','    fin_cases j',
           *(f'    · exact {owner}.p{j}_nonneg _ hcover' for j,owner in enumerate(owners)),
           f'  have hg (j : Fin {1+len(polys)}) : 0 ≤ value x (g j) := by',
           '    refine Fin.cases anchor0.le (fun i => ?_) j',
           '    change 0 ≤ value x (SectionEmbedding.liftTable first (low i))',
           '    rw [SectionEmbedding.value_lift first first.injective]', '    exact hlow i',
           '  exact SectionCombination.value_pos_of_check 2 1 1 (terms 8) g 0 [] pieces checked x hx anchor0 (fun p _ => hg p.2)','',
           'end OMA.MDO4.SixCrossedSmallSign','']
    (target/'SixCrossedSmallSign.lean').write_text('\n'.join(out),encoding='utf8',newline='\n')
    return len(polys)


def render_large(rows, target):
    for k, (p, r) in enumerate(rows, 1):
        name = f'SixCrossedLarge{k}'
        L = max(8,max(map(sum,p)))
        d = L+2
        flag = 'true' if k == 1 else 'false'
        out = ['import MDO4.CrossedChartSign','', '/-! Cleared crossed-pair coefficient generated by `SixCrossedData.py`. -/',
               '', f'namespace OMA.MDO4.{name}', '', 'open SectionPolynomial (Term value)', '',
               'set_option maxRecDepth 64000', 'set_option maxHeartbeats 48000000','',
               'def p : List (Term 5) := ['+',\n  '.join(term(z,e) for e,z in sorted(p.items()))+']','',
               'private def remainder : List ℕ := '+code_list(nat_codes(r,16)), '',
               f'private theorem checked : CrossedChartSign.check {d} {L} 16 {flag} p remainder = true := by',
               '  decide +kernel','',
               'theorem nonneg (x z : Fin 5 → ℝ) (hz : ∀ i, 0 ≤ z i)',
               '    (rep : ProjectiveSection.Represents ThreePrincipalCrossed.large x z) (h : ThreePrincipalCrossed.signs z) :',
               f'    0 ≤ value x p := CrossedChartSign.nonneg {d} {L} 16 {flag} p remainder checked x z hz rep h','',
               f'end OMA.MDO4.{name}','']
        (target/(name+'.lean')).write_text('\n'.join(out),encoding='utf8',newline='\n')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('destination', type=Path)
    args = parser.parse_args()
    q = section_terms(8, AXES)
    n = render_small(q, args.destination)
    big = large_data(q)
    render_large(big, args.destination)
    print(f'{n} small principal polynomials, large residual lengths {[len(r) for _,r in big]}')
