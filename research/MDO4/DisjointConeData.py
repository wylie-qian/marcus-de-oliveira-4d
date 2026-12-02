"""Reproduce both compressed principal sections and their four-generator certificates."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
import json
from math import comb, lcm
from pathlib import Path
import re

from HoldenFiveCycles import add, scale
from HoldenSubface import multiply
from IsoclinicGlobal import require
from SixPrincipalData import code_list, nat_codes, section_terms, term


HERE = Path(__file__).resolve().parent
CASES = {24:(0,1,3,4,11,12), 28:(0,1,3,6,9,10)}
RADIX = 12


def variable(i):
    return {tuple(int(j == i) for j in range(5)): 1}


def times(*factors):
    p = variable(-1)
    for f in factors:
        p = multiply(p,f)
    return p


def generators():
    one = variable(-1)
    a,y,v,f,g = map(variable,range(5))
    J = add(y,f,scale(times(a,y,f),-1))
    K = add(v,g,scale(times(a,v,g),-1))
    D = add(times(add(one,f),add(one,g)),a,scale(times(a,f,g),-1))
    P = add(times(add(times(a,a),a,one),add(f,g)),a,one,times(add(a,one,scale(times(a,a),-2)),f,g))
    return [J,K,D,times(add(one,f),add(one,g),P)]


def transform(p, high):
    d = max(e[0] for e in p)
    result = Counter()
    for (a,*e), v in p.items():
        k = a if high else d-a
        for h in range(k+1):
            result[(h if high else h+a,*e)] += v*comb(k,h)
    return {e:v for e,v in result.items() if v}


def rows(j):
    original = section_terms(j,CASES[j])
    q = {(e[1],e[0],*e[2:]):v for e,v in original.items()} if j == 24 else original
    H, M, L = max(e[1] for e in q), max(sum(e[1:]) for e in q), max(map(sum,q))
    output = defaultdict(Counter)
    for (a,b,*e),v in q.items():
        m = M-b-sum(e)
        for k in range(m+1):
            output[b+k][(H+a-b,*e)] += v*comb(m,k)
    ps = [{e:v for e,v in output[k].items() if v} for k in range(M+1)]
    while not ps[-1]:
        ps.pop()
    text = (HERE/'FiveSectionData.lean').read_text(encoding='utf8')
    row = re.search(r'private def row43 : .*? := \[(.*?)\]\s*\n\n',text,re.S)[1]
    q0 = {tuple(map(int,e.split(','))): int(v) for v,e in re.findall(r'⟨(-?\d+), !\[([\d ,]+)\]⟩',row)}
    require(ps[0] == {(e[0]+H,*e[1:]):v for e,v in q0.items()},'Incorrect five-axis constant slice')
    return L,H,M,ps


def certificate(p, high, ls):
    g = [transform(q,high) for q in generators()]
    target = transform(p,high)
    scale = lcm(*(Fraction(z).denominator for _,_,z in ls))
    remainder = Counter({e:c*scale for e,c in target.items()})
    weights = [Counter() for _ in g]
    d = max(map(max,target))
    for i,shift,z in ls:
        weight = Fraction(z)*scale
        require(0 <= i < len(g) and len(shift) == 5 and min(shift) >= 0 and weight.denominator == 1 and weight > 0,
                'Invalid conic weight')
        weights[i][tuple(shift)] += int(weight)
        for e,v in g[i].items():
            exp = tuple(a+b for a,b in zip(e,shift))
            d = max(d,*exp)
            remainder[exp] -= v*int(weight)
    require(min(remainder.values()) >= 0,'A reconstructed conic remainder is negative')
    pos = {e:v for e,v in remainder.items() if v}
    return d,(scale,nat_codes(pos,RADIX),[nat_codes(w,RADIX) for w in weights])


def signed(p):
    return '['+',\n  '.join(term(v,e) for e,v in sorted(p.items()))+']'


def pack_cert(c):
    s,r,ws = c
    return f'⟨{s}, '+code_list(r)+', !['+',\n    '.join(code_list(w) for w in ws)+']⟩'


def generator_source():
    gs = generators()
    return '\n'.join(['import MDO4.SixDisjointCosts','','/-! Two DCF inequalities and the crossed factors from the same projected unitary. -/',
        'namespace OMA.MDO4.DisjointConeGenerators','','open SectionPolynomial (Term value)',
        'open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)',
        'open BudgetSymmetry (ordinaryCost_stabilizer exceptional_stabilizer stabilizerUnitary)','',
        'def generator : Fin 4 → List (Term 5) := !['+',\n  '.join(signed(g) for g in gs)+']','',
        'theorem nonneg (U : SpectralOrbit.Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)',
        '    (hc : (∑ i, x i*ordinaryCost (weight U) ((![0,3,5,9,10] : Fin 5 → Fin 13) i)) <',
        '      -expectation (weight U) exceptional) (j : Fin 4) : 0 ≤ value x (generator j) := by',
        '  let m := ordinaryCost (weight U)', '  let limit := -expectation (weight U) exceptional',
        '  have hm (i : Fin 13) : 0 ≤ m i := ordinaryCost_nonneg U i',
        '  have H : x 0*m 0+x 1*m 3+x 2*m 5+x 3*m 9+x 4*m 10 < limit := by',
        '    rw [Fin.sum_univ_five] at hc','    exact hc',
        '  have hJ := FiveChamberCosts.dcf_nonneg U (hx 0) (hx 1) (hx 3)',
        '    (by change x 0*m 0+x 1*m 3+x 3*m 9 < limit; linarith only [H,mul_nonneg (hx 2) (hm 5),mul_nonneg (hx 4) (hm 10)])',
        '  have hK : 0 ≤ FiveChamberCosts.joint (x 0) (x 2) (x 4) := by',
        '    apply FiveChamberCosts.dcf_nonneg (stabilizerUnitary 16 U) (hx 0) (hx 2) (hx 4)',
        '    rw [exceptional_stabilizer,ordinaryCost_stabilizer,ordinaryCost_stabilizer,ordinaryCost_stabilizer]',
        '    change x 0*m 0+x 2*m 5+x 4*m 10 < limit',
        '    linarith only [H,mul_nonneg (hx 1) (hm 3),mul_nonneg (hx 3) (hm 9)]',
        '  have hD := FiveChamberCosts.dff_pos U (hx 0) (hx 3) (hx 4)',
        '    (by change x 0*m 0+x 3*m 9+x 4*m 10 < limit; linarith only [H,mul_nonneg (hx 1) (hm 3),mul_nonneg (hx 2) (hm 5)])',
        '  have hP := SixDisjointCosts.spectral_pos_of_crossed (hx 0) (hx 3) (hx 4) hD',
        '  have he : value x (generator j) = (![FiveChamberCosts.joint (x 0) (x 1) (x 3),',
        '      FiveChamberCosts.joint (x 0) (x 2) (x 4),FiveChamberCosts.crossed (x 0) (x 3) (x 4),',
        '      (1+x 3)*(1+x 4)*FiveFractionalBudget.spectralDff (x 0) (x 3) (x 4)] : Fin 4 → ℝ) j := by',
        '    fin_cases j <;> norm_num [generator,value,Fin.prod_univ_five,Matrix.cons_val_two,Matrix.cons_val_three,',
        '      Matrix.cons_val_four,FiveChamberCosts.joint,FiveChamberCosts.crossed,FiveFractionalBudget.spectralDff] <;> ring',
        '  rw [he]','  fin_cases j','  · exact hJ','  · exact hK','  · exact hD.le',
        '  · exact mul_nonneg (mul_nonneg (add_nonneg zero_le_one (hx 3)) (add_nonneg zero_le_one (hx 4))) hP.le','',
        'end OMA.MDO4.DisjointConeGenerators',''])


def row_source(j,k,p,certs):
    name = f'DisjointCone{j}Part{k}'
    out = ['import MDO4.DisjointConeGenerators','import MDO4.UnitIntervalCone','',
           '/-! Coefficient in the compressed principal variable. Generated by `DisjointConeData.py`. -/',
           f'namespace OMA.MDO4.{name}','','open SectionPolynomial (Term value)',
           'open DisjointConeGenerators (generator)','', 'set_option maxRecDepth 32000',
           'set_option maxHeartbeats 12000000','', 'def p : List (Term 5) := '+signed(p),'']
    if min(p.values()) < 0:
        d = max(c[0] for c in certs)
        out += ['private def c (high : Bool) : UnitIntervalCone.Certificate 4 :=',
                '  if high then '+pack_cert(certs[1][1])+' else '+pack_cert(certs[0][1]),'',
                f'private theorem checked (b : Bool) : UnitIntervalCone.check {d} {RADIX} b 0 generator p (c b) = true := by',
                '  cases b <;> decide +kernel','',
                'theorem nonneg (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i) (hg : ∀ i, 0 ≤ value x (generator i)) :',
                f'    0 ≤ value x p := UnitIntervalCone.nonneg {d} {RADIX} 0 generator p c checked x hx hg']
    else:
        out += ['theorem nonneg (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i) (_ : ∀ i, 0 ≤ value x (generator i)) :',
                '    0 ≤ value x p := by','  apply SectionPolynomial.value_nonneg x hx',
                '  have h : p.all (fun t => decide (0 ≤ t.coefficient)) = true := by decide +kernel',
                '  simpa only [List.all_eq_true,decide_eq_true_eq] using h']
    return '\n'.join(out+['',f'end OMA.MDO4.{name}',''])


def assembly(j,L,H,M,count):
    mods = [f'DisjointCone{j}Part{k}' for k in range(1,count+1)]
    swap,r = ('true',2) if j == 24 else ('false',1)
    name = f'DisjointConeRow{j}'
    q = section_terms(j,CASES[j])
    d = L+max(e[1 if j==24 else 0] for e in q)
    return '\n'.join([*(f'import MDO4.{n}' for n in mods),'import MDO4.DisjointConeHead','import MDO4.SixSectionData','',
        '/-! Apply the two principal intervals to the given unitary on the full six-axis support. -/',
        f'namespace OMA.MDO4.{name}','','open SectionPolynomial (Term value)','open SixSectionData (axes terms)',
        'open DisjointProjection (tail)','open DisjointConeHead (head)','',
        'set_option maxRecDepth 48000','set_option maxHeartbeats 48000000','',
        'private def rest : List (List (Term 5)) := ['+', '.join(m+'.p' for m in mods)+']','',
        f'private theorem checked : DisjointProjection.check {d} {L} {H} {M} {swap} (terms {j}) head rest = true := by',
        '  decide +kernel','',
        'theorem evaluate_pos (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i)',
        f'    (hc : (∑ i, x i*BlockGapCoordinates.ordinaryCost (weight U) (axes {j} i)) <',
        '      -BlockGapCoordinates.expectation (weight U) BlockGapCoordinates.exceptional) :',
        f'    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (terms {j})) := by',
        f'  obtain ⟨z,hz,ha,rep,hcost⟩ := DisjointProjection.parameters U {swap} {r} (axes {j})',
        '    (by decide +kernel) (by decide +kernel) x hx hc',
        '  let y := z ∘ tail','  have hy (i) : 0 ≤ y i := hz (tail i)',
        '  have h0 := DisjointConeHead.positive _ y hy ha hcost',
        f'  have hg := DisjointConeGenerators.nonneg (BudgetSymmetry.stabilizerUnitary {r} U) y hy hcost',
        '  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial]',
        f'  apply DisjointProjection.positive {d} {L} {H} {M} {swap} _ head rest checked x z hz ha rep h0',
        '  intro p hp','  simp only [rest,List.mem_cons,List.not_mem_nil,or_false] at hp',
        '  rcases hp with '+' | '.join('rfl' for _ in mods),
        *(f'  · exact {m}.nonneg y hy hg' for m in mods),'',f'end OMA.MDO4.{name}',''])


def render(dest):
    weights = json.loads((HERE/'disjoint-compressed-weights.json').read_text(encoding='utf8'))
    (dest/'DisjointConeGenerators.lean').write_text(generator_source(),encoding='utf8',newline='\n')
    total = 0
    for j in CASES:
        L,H,M,ps = rows(j)
        for k,p in enumerate(ps[1:],1):
            cs = [certificate(p,high,weights.pop(f'{j}/{reg}/{k}')) for high,reg in [(False,'low'),(True,'high')]]
            (dest/f'DisjointCone{j}Part{k}.lean').write_text(row_source(j,k,p,cs),encoding='utf8',newline='\n')
            total += 1
        (dest/f'DisjointConeRow{j}.lean').write_text(assembly(j,L,H,M,len(ps)-1),encoding='utf8',newline='\n')
        print(f'Row {j} uses principal degree {H}, scale degree {M}, total degree {L}, and {len(ps)-1} slopes.')
    require(not weights,'Unused conic certificate')
    print(f'Checked all {total} nonconstant slices on both principal intervals.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('destination',type=Path)
    render(parser.parse_args().destination)
