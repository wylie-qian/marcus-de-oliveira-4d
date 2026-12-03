"""Recheck and render the three original-coordinate row 4 cone certificates."""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
import json
from math import lcm
from pathlib import Path

from FiveChamberData import HERE, lean_vector
from HoldenDoubleCap import A, T, C, F, G, H, ONE, product
from HoldenFiveCycles import add, scale
from HoldenPrincipalDFFCap import data, shift_a, bounded_a
from IsoclinicGlobal import require
from MixedCapData import remainder


def symmetric():
    """Move from two principal coordinates to their sum and product."""
    original=data()
    sums=[scale(ONE,2),T]
    for _ in range(2,max(max(p[1:3]) for p in original)+1):
        sums.append(add(product(T,sums[-1]),scale(product(C,sums[-2]),-1)))
    rows=[]
    for (a,b,c,d,e,f),v in original.items():
        require(original[a,c,b,d,e,f]==v,'The original principals are not symmetric')
        if b>=c:
            rows.append(product({(a,0,c,d,e,f):v},sums[b-c] if b>c else ONE))
    return add(*rows)


def minus(a,b):
    return add(a,scale(b,-1))


def formulas(q):
    a,s,p,y,f,g=A,T,C,F,G,H
    s2=product(s,s)
    a2=product(a,a)
    u=minus(ONE,product(a,s))
    def crossed(b,c):
        return add(product(add(u,b),add(u,c)),product(a,minus(product(u,u),product(b,c))))
    def spectral(b,c):
        return add(product(add(a2,a,ONE),u,add(b,c)),product(add(a,ONE),u,u),
                   product(add(ONE,a,scale(a2,-2)),b,c))
    cross={e:v for e,v in q.items() if e[1]==e[2]==0}
    D=max(sum(e[3:]) for e in cross)
    powers=[ONE]
    for _ in range(D):
        powers.append(product(powers[-1],u))
    four=add(*(product({e:v},powers[D-sum(e[3:])]) for e,v in cross.items()))
    return {'delta':u, 'mixed':add(u,product(minus(scale(a,2),ONE),p)),
            'joint':minus(product(u,add(y,f)),product(a,y,f)), 'pair':minus(ONE,p),
            'starTotal':add(scale(ONE,2),scale(product(a,s),-1),scale(p,-2)),
            'starProduct':add(u,product(a2,p),scale(p,-2),product(a,s,p),product(p,p)),
            'discriminant':minus(s2,scale(p,4)), 'sProduct':minus(s2,p),
            'sum':add(scale(ONE,2),scale(a,-1),scale(s,-1)), 'lower':add(ONE,scale(s,-1),p),
            'Smax':minus(scale(ONE,2),s), 'largeS':minus(s,ONE),
            'upper':add(s,scale(ONE,-1),scale(p,-1)), 'bigPair':minus(u,product(minus(ONE,a),p)),
            'sCap':minus(ONE,s), 'pCap':minus(ONE,scale(p,4)), 'tightP':minus(ONE,scale(product(a2,p),4)),
            'tightS':minus(s,scale(product(a,p),4)), 'cross':crossed(f,g), 'spectral':spectral(f,g),
            'shifted':crossed(f,add(g,y)), 'shiftedSpec':spectral(f,add(g,y)), 'four':four}


NAMES={'delta':'slack','mixed':'mix','joint':'joint','pair':'pair','starTotal':'starSum',
       'starProduct':'starProduct','discriminant':'discriminant','sProduct':'productGap',
       'sum':'smallSum','lower':'smallProduct','Smax':'smallCap','largeS':'largeSum',
       'upper':'largeProduct','bigPair':'largePair','sCap':'sumCap','pCap':'productCap',
       'tightP':'tightProduct','tightS':'tightSum','cross':'crossed','spectral':'spectral',
       'shifted':'shifted','shiftedSpec':'shiftedSpectral'}
REGIONS=(('small','low-small',False),('otherLarge','low-big',False),('pivotLarge','high',True))


def box(poly):
    return [max(e[i] for e in poly) for i in range(6)]


def inputs(payload):
    q=symmetric()
    gs=formulas(q)
    for region,label,upper in REGIONS:
        terms=payload[label]
        chart=shift_a if upper else bounded_a
        anchor=gs['four' if upper else 'mixed']
        raw={}
        for (name,_),_ in terms:
            tags=name.split('*')
            require(len(tags) in (1,2) and all(tag in NAMES for tag in tags),'Unknown row 4 cost')
            g=product(*(gs[tag] for tag in tags))
            raw[name]=product(*(chart(gs[tag]) for tag in tags))
            require(raw[name]==chart(g),'Inconsistent denominator clearing')
        transformed_anchor=chart(anchor) if upper else product(add(ONE,A),chart(anchor))
        require(minus(chart(q),transformed_anchor)==chart(minus(q,anchor)),
                'The anchor must use the target clearing degree')
        residual=remainder(minus(chart(q),transformed_anchor),raw,[(name,e,w) for (name,e),w in terms])
        D=lcm(*(Fraction(w).denominator for _,w in terms))
        radix=1+max(max(e) for (_,e),_ in terms)
        boxes=[max(a,b) for a,b in zip(box(chart(q)),box(transformed_anchor),strict=True)]
        groups=defaultdict(list)
        for (name,e),w in terms:
            c=D*Fraction(w)
            require(c.denominator==1 and c>0,'Invalid integral multiplier')
            groups[name].append(c.numerator*radix**6+sum(p*radix**i for i,p in enumerate(e)))
            boxes=[max(candidate,a+b) for candidate,a,b in zip(boxes,box(raw[name]),e,strict=True)]
        if upper:
            # The Laurent expansion of the four-axis anchor uses the termwise bounds.
            four=part_four(q)
            free=max(sum(e[3:]) for e in four)
            boxes[0]=max(boxes[0],max(e[0]+free-sum(e[3:]) for e in four))
            boxes[1]=max(boxes[1],free)
        print(label,len(terms),'multipliers, denominator',D,'and',len(residual),'residual terms',flush=True)
        yield region,groups,D,radix,boxes


def part_four(q):
    return {e:v for e,v in q.items() if e[1]==e[2]==0}


def render(data_file, polynomial_file, payload):
    q=symmetric()
    sections=list(inputs(payload))
    codes=[]
    for e,v in sorted(q.items()):
        require(-64<=v<64 and max(e)<4,'Polynomial term does not fit its code')
        codes.append(128*sum(a*4**i for i,a in enumerate(e))+v+64)
    packed=','.join(map(str,codes))
    polynomial_file.write_text(POLYNOMIAL.replace('CODES',packed),encoding='utf8',newline='\n')
    out=['import MDO4.CompactRow4Anchor','',
         '/-! Exact reflected witnesses for the three row 4 chambers. -/',
         'namespace OMA.MDO4.CompactRow4Data','',
         'open SectionExpression (Expr)',
         'open SectionPolynomial (Term value)',
         'open CompactRow4Core (Certificate parameter residual)',
         'open CompactRow4Costs (Chamber Factor factor raw)',
         'open CompactRow4Projection (Budget Facts)',
         'open CompactRow4Polynomial (coefficients)',
         'open FiveChamberCertificate (constant constant_value coordinate coordinate_value)',
         'open UnitIntervalCone (transform)','',
         'private abbrev size : Chamber → ℕ']
    for region,groups,_,_,_ in sections:
        out.append(f'  | .{region} => {len(groups)}')
    out+=['','private def generators : (r : Chamber) → Fin (size r) → Factor × Option Factor']
    for region,groups,_,_,_ in sections:
        labels=[n.split('*') for n in sorted(groups)]
        specs=[f'(.{NAMES[a]}, '+('none' if not b else f'some .{NAMES[b[0]]}')+')' for a,*b in labels]
        out.append(f'  | .{region} => '+lean_vector(specs))
    out+=['','private def c : (r : Chamber) → Certificate (size r)']
    for region,groups,D,radix,_ in sections:
        out.append(f'  | .{region} => ⟨{D},{radix},['+',\n    '.join(f'({i},{groups[n]})' for i,n in enumerate(sorted(groups)))+']⟩')
    out+=['','private def box : Chamber → Fin 6 → ℕ']
    for region,_,_,_,degrees in sections:
        out.append(f'  | .{region} => '+lean_vector(degrees))
    out += ['','set_option maxRecDepth 36000','set_option maxHeartbeats 0','',*PROOF.splitlines()]
    data_file.write_text('\n'.join(out)+'\n',encoding='utf8',newline='\n')


POLYNOMIAL='''import MDO4.SixSectionData

/-! The polynomial in the pivot, the sum and product of the other principals, and the three remaining axes. -/
namespace OMA.MDO4.CompactRow4Polynomial

open SectionPolynomial (Term)

def coefficients : List (Term 6) :=
  ([CODES] : List ℕ).map fun c =>
    ⟨((c%128 : ℕ) : ℤ)-64,fun i => c/128/(4^i.val)%4⟩

def boundary : List (Term 6) :=
  coefficients.filter fun t => decide (t.powers 1=0 ∧ t.powers 2=0)

end OMA.MDO4.CompactRow4Polynomial
'''

PROOF='''private def cost (r : Chamber) (k : Factor) : Expr 6 :=
  transform r.upper 0 (CompactCoefficientExpressions.terms (factor r k))

private def generator (r : Chamber) (j : Fin (size r)) : Expr 6 :=
  match (generators r j).2 with
  | none => cost r (generators r j).1
  | some k => .mul (cost r (generators r j).1) (cost r k)

private def target (r : Chamber) : Expr 6 := transform r.upper 0 coefficients

private def anchor : Chamber → Expr 6
  | .pivotLarge => FiveChamberUnitInterval.translated 0 CompactRow4Anchor.high
  | r => .mul (.add (constant 1) (coordinate 0)) (cost r .mix)

private theorem checked (r : Chamber) : SectionExpression.checkNonnegativeAt (box r) 30
    (residual (c r) (target r) (anchor r) (generator r)) = true := by
  cases r <;> decide +kernel

private theorem cost_nonneg (r : Chamber) (x : Fin 6 → ℝ)
    (hx : ∀ j, 0 ≤ x j) (h : Facts x) (hr : r.admits x)
    (k : Factor) : 0 ≤ (cost r k).value (parameter r.upper 0 (raw x)) := by
  obtain ⟨v,hv,he⟩ := CompactRow4Core.chart_value r.upper 0 (raw x)
    (CompactRow4Costs.raw_nonneg hx) (r.interval x hr) (CompactCoefficientExpressions.terms (factor r k))
  rw [cost,he,CompactCoefficientExpressions.value_terms]
  exact mul_nonneg hv.le (CompactRow4Costs.factor_nonneg x hx h r hr k)

private theorem generator_nonneg (r : Chamber) (x : Fin 6 → ℝ)
    (hx : ∀ j, 0 ≤ x j) (h : Facts x) (hr : r.admits x)
    (j : Fin (size r)) : 0 ≤ (generator r j).value (parameter r.upper 0 (raw x)) := by
  unfold generator
  split
  · exact cost_nonneg r x hx h hr _
  · exact mul_nonneg (cost_nonneg r x hx h hr _) (cost_nonneg r x hx h hr _)

private theorem mix_cost_pos (r : Chamber) (x : Fin 6 → ℝ) (hx : ∀ j, 0 ≤ x j) (hr : r.admits x)
    (h : Facts x) :
    0 < (.mul (.add (constant 1) (coordinate 0)) (cost r .mix) : Expr 6).value
      (parameter r.upper 0 (raw x)) := by
  obtain ⟨v,hv,he⟩ := CompactRow4Core.chart_value r.upper 0 (raw x) (CompactRow4Costs.raw_nonneg hx)
    (r.interval x hr) (CompactCoefficientExpressions.terms (factor r .mix))
  simp only [Expr.value,constant_value,coordinate_value,Int.cast_one,cost,he,CompactCoefficientExpressions.value_terms]
  exact mul_pos (add_pos_of_pos_of_nonneg zero_lt_one
    (CompactRow4Core.parameter_nonneg r.upper 0 (raw x) (CompactRow4Costs.raw_nonneg hx) (r.interval x hr) 0))
    (mul_pos hv (CompactRow4Costs.mix_pos r x h))

theorem value_pos (r : Chamber) (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hb : Budget U x) (hr : r.admits x) : 0 < value (raw x) coefficients := by
  have h := CompactRow4Projection.facts U x hx hb
  have ha : 0 < (anchor r).value (parameter r.upper 0 (raw x)) := by
    cases r
    · exact mix_cost_pos .small x hx hr h
    · exact mix_cost_pos .otherLarge x hx hr h
    · rw [anchor,Chamber.upper,show parameter true 0 (raw x) = Function.update (raw x) 0 ((raw x) 0-1) by
        simp [parameter],FiveChamberUnitInterval.translated_value]
      exact CompactRow4Anchor.high_pos x hx h
  have hn := CompactRow4Costs.raw_nonneg hx
  have hz := CompactRow4Core.parameter_nonneg r.upper 0 (raw x) hn (r.interval x hr)
  have hm : 0 < (c r).scale := by cases r <;> decide
  have ht := CompactRow4Core.positive (c r) (target r) (anchor r) (generator r)
    hm (box r) 30 (checked r) _ hz ha (generator_nonneg r x hx h hr)
  obtain ⟨v,hv,he⟩ := CompactRow4Core.chart_value r.upper 0 (raw x) hn (r.interval x hr) coefficients
  rw [target,he] at ht
  exact (mul_pos_iff_of_pos_left hv).mp ht

end OMA.MDO4.CompactRow4Data'''


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('destination',type=Path,help='Output directory for the two Lean modules')
    parser.add_argument('--weights',type=Path,default=HERE/'row4-compact-weights.json')
    args=parser.parse_args()
    render(args.destination/'CompactRow4Data.lean',args.destination/'CompactRow4Polynomial.lean',
           json.loads(args.weights.read_text(encoding='utf8')))
